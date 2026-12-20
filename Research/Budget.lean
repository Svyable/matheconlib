/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import Trade

/-!
# The deterministic bilateral trade frontier without subsidies

Utilities are measured relative to the initial endowment. A positive charge
is paid by the buyer and a positive receipt is paid to the seller. The two
amounts may differ, including off trade. No monotonicity or threshold form
is assumed. Only the welfare test is restricted by the tolerance k.
-/
namespace Trade.Budget

/-- Order and subtraction facts needed of a currency. The value grid is integral,
but transfers need not be in the image of tick. -/
structure Currency (A : Type) [LE A] [Sub A] where
  tick : Nat → A
  refl : ∀ a : A, a ≤ a
  trans : ∀ {a b c : A}, a ≤ b → b ≤ c → a ≤ c
  grid : ∀ {i j}, tick i ≤ tick j ↔ i ≤ j
  left : ∀ {a b c : A}, a - c ≤ b - c ↔ a ≤ b
  right : ∀ {a b c : A}, c - a ≤ c - b ↔ b ≤ a
  nonneg : ∀ {a b : A}, tick 0 ≤ a - b ↔ b ≤ a
  nonpos : ∀ {a b : A}, a - b ≤ tick 0 ↔ a ≤ b
  zero : tick 0 - tick 0 = tick 0

def ticks : Currency Int where
  tick := fun i => (i : Int)
  refl := by intros; omega
  trans := by intros; omega
  grid := by intros; omega
  left := by intros; omega
  right := by intros; omega
  nonneg := by intros; change (0 : Int) ≤ _ ↔ _; omega
  nonpos := by intros; change _ ≤ (0 : Int) ↔ _; omega
  zero := rfl

structure Protocol (A : Type) (m : Nat) where
  B : Nat → Fin m
  S : Nat → Fin m
  trade : Fin m → Fin m → Bool
  charge : Fin m → Fin m → A
  receipt : Fin m → Fin m → A

variable {A : Type} [LE A] [Sub A] {n m k : Nat}
variable (C : Currency A) (P : Protocol A m)

def buyerU (b : Nat) (x y : Fin m) :=
  C.tick (if P.trade x y then b else 0) - P.charge x y

def sellerU (s : Nat) (x y : Fin m) :=
  P.receipt x y - C.tick (if P.trade x y then s else 0)

/-- Dominance against every opposing message, participation at prescribed
profiles and no deficit at every message pair. -/
structure Valid (n : Nat) : Prop where
  buyerIC : ∀ b, b < n → ∀ x y, buyerU C P b x y ≤ buyerU C P b (P.B b) y
  sellerIC : ∀ s, s < n → ∀ x y, sellerU C P s x y ≤ sellerU C P s x (P.S s)
  buyerIR : ∀ b s, b < n → s < n → C.tick 0 ≤ buyerU C P b (P.B b) (P.S s)
  sellerIR : ∀ b s, b < n → s < n → C.tick 0 ≤ sellerU C P s (P.B b) (P.S s)
  budget : ∀ x y, P.receipt x y ≤ P.charge x y

def LossLE (P : Protocol A m) (n k : Nat) : Prop :=
  ∀ b s, b < n → s < n →
    if P.trade (P.B b) (P.S s) then s ≤ b + k else b ≤ s + k

def Possible (n m k : Nat) : Prop :=
  ∃ P : Protocol A m, Valid C P n ∧ LossLE P n k

def Balanced (n m k : Nat) : Prop :=
  ∃ P : Protocol A m, Valid C P n ∧ LossLE P n k ∧ ∀ x y, P.receipt x y = P.charge x y

variable {C P}

/-- At two realized trades the second seller's cost cannot exceed the first
buyer's value. The decisive comparison is at the crossed profile (d,s). -/
theorem Valid.cross (h : Valid C P n) {b s d t : Nat}
    (hb : b < n) (hs : s < n) (hd : d < n) (ht : t < n)
    (u : P.trade (P.B b) (P.S s) = true) (v : P.trade (P.B d) (P.S t) = true) :
    t ≤ b := by
  have a := h.buyerIR b s hb hs
  have z := h.sellerIR d t hd ht
  have l := h.buyerIC d hd (P.B b) (P.S s)
  have r := h.sellerIC s hs (P.B d) (P.S t)
  have q := h.budget (P.B d) (P.S s)
  simp only [buyerU, sellerU, u, v, ↓reduceIte] at a z l r
  have ab := C.nonneg.mp a
  have tz := C.nonneg.mp z
  apply C.grid.mp
  cases e : P.trade (P.B d) (P.S s) with
  | true =>
    simp only [e, ↓reduceIte] at l r
    exact C.trans tz (C.trans (C.left.mp r) (C.trans q (C.trans (C.right.mp l) ab)))
  | false =>
    have ir := h.sellerIR d s hd hs
    have ir' := h.buyerIR d t hd ht
    simp only [sellerU, buyerU, v, e, Bool.false_eq_true, ↓reduceIte] at ir ir' l
    have pc := C.trans (C.nonneg.mp ir) q
    have dz := C.trans (h.budget _ _) (C.nonneg.mp ir')
    have db := C.nonpos.mp (C.trans l (C.nonpos.mpr pc))
    exact C.trans tz (C.trans dz (C.trans db ab))

/-- A single posted price covers every realized trade. It can add only
weakly efficient trades. Choose the largest seller cost at which trade occurs. -/
theorem Valid.cover (h : Valid C P n) :
    ∃ p : Nat, ∀ b s, b < n → s < n → P.trade (P.B b) (P.S s) = true → s ≤ p ∧ p ≤ b := by
  let sold := fun s => s < n ∧ ∃ b, b < n ∧ P.trade (P.B b) (P.S s) = true
  have aux : ∀ a : Nat, ∃ p, (p = 0 ∨ sold p) ∧ ∀ s, s < a → sold s → s ≤ p := by
    intro a
    induction a with
    | zero => exact ⟨0, Or.inl rfl, by intros; omega⟩
    | succ a ih =>
      by_cases ha : sold a
      · exact ⟨a, Or.inr ha, by intros; omega⟩
      obtain ⟨p, hp, bound⟩ := ih
      refine ⟨p, hp, fun s hs hss => bound s ?_ hss⟩
      have : s ≠ a := by intro e; exact ha (e ▸ hss)
      omega
  obtain ⟨p, hp, bound⟩ := aux n
  refine ⟨p, fun b s hb hs u => ⟨bound s hs ⟨hs,b,hb,u⟩, ?_⟩⟩
  rcases hp with rfl | ⟨ht,d,hd,v⟩
  · omega
  · exact h.cross hb hs hd ht u v

/-- An excessive grid forces disjoint mandatory trades. -/
theorem Possible.bound (h : Possible C n m k) : n ≤ 2 * k + 3 := by
  obtain ⟨P, valid, loss⟩ := h
  apply Nat.le_of_not_lt
  intro bad
  have force : ∀ b s, b < n → s < n → s + k < b → P.trade (P.B b) (P.S s) = true := by
    intro b s hb hs gap
    have := loss b s hb hs
    split at this <;> first | assumption | omega
  have u := force (k+1) 0 (by omega) (by omega) (by omega)
  have v := force (2*k+3) (k+2) (by omega) (by omega) (by omega)
  have := valid.cross (by omega) (by omega) (by omega) (by omega) u v
  omega

/-- A one-message alphabet always rejects. Otherwise message 1 means accept. -/
def vote (hm : 0 < m) (a : Prop) [Decidable a] : Fin m :=
  ⟨if 1 < m ∧ a then 1 else 0, by split <;> omega⟩

@[simp] theorem vote_iff (hm : 0 < m) (a : Prop) [Decidable a] :
    (vote hm a).val = 1 ↔ 1 < m ∧ a := by
  simp [vote]

def post (C : Currency A) (hm : 0 < m) (p : Nat) : Protocol A m where
  B b := vote hm (p ≤ b)
  S s := vote hm (s ≤ p)
  trade x y := decide (x.val = 1 ∧ y.val = 1)
  charge x y := if x.val = 1 ∧ y.val = 1 then C.tick p else C.tick 0
  receipt x y := if x.val = 1 ∧ y.val = 1 then C.tick p else C.tick 0

variable (C) (hm : 0 < m) (p : Nat)

private theorem bu (b : Nat) (x y : Fin m) :
    buyerU C (post C hm p) b x y =
    if x.val = 1 ∧ y.val = 1 then C.tick b - C.tick p else C.tick 0 := by
  simp only [buyerU, post, decide_eq_true_eq]
  split <;> simp [C.zero]

private theorem su (s : Nat) (x y : Fin m) :
    sellerU C (post C hm p) s x y =
    if x.val = 1 ∧ y.val = 1 then C.tick p - C.tick s else C.tick 0 := by
  simp only [sellerU, post, decide_eq_true_eq]
  split <;> simp [C.zero]

/-- Accepting exactly the weakly beneficial offers is dominant, including at ties. -/
theorem post_valid : Valid C (post C hm p) n := by
  constructor
  · intro b _ x y
    rw [bu, bu]
    simp only [post, vote_iff]
    split <;> split
    · apply C.refl
    · apply C.nonpos.mpr; apply C.grid.mpr; omega
    · apply C.nonneg.mpr; apply C.grid.mpr; omega
    · apply C.refl
  · intro s _ x y
    rw [su, su]
    simp only [post, vote_iff]
    split <;> split
    · apply C.refl
    · apply C.nonpos.mpr; apply C.grid.mpr; omega
    · apply C.nonneg.mpr; apply C.grid.mpr; omega
    · apply C.refl
  · intro b s _ _
    rw [bu]
    simp only [post, vote_iff]
    split
    · apply C.nonneg.mpr; apply C.grid.mpr; omega
    · apply C.refl
  · intro b s _ _
    rw [su]
    simp only [post, vote_iff]
    split
    · apply C.nonneg.mpr; apply C.grid.mpr; omega
    · apply C.refl
  · intro x y
    apply C.refl

/-- A single fixed price attains the frontier. -/
theorem attain (hm : 0 < m) (cap : n ≤ 2 * k + 3) (one : m = 1 → n ≤ k + 1) :
    Balanced C n m k := by
  refine ⟨post C hm (k+1), post_valid C hm _, ?_, fun _ _ => rfl⟩
  intro b s hb hs
  simp only [post, decide_eq_true_eq, vote_iff]
  split <;> omega

theorem weak_of_balanced (h : Balanced C n m k) : Possible C n m k := by
  obtain ⟨P, v, l, _⟩ := h
  exact ⟨P, v, l⟩

/-- Sharp no-subsidy frontier. The single-message case reuses the communication theorem. -/
theorem possible_iff (hm : 0 < m) : Possible C n m k ↔ n ≤ 2*k + 3 ∧ (m = 1 → n ≤ k+1) := by
  constructor
  · intro h
    refine ⟨h.bound, ?_⟩
    rintro rfl
    obtain ⟨P, _, loss⟩ := h
    have f : Trade.Feasible n 1 k := ⟨P.B, P.S, P.trade, loss⟩
    simpa using f.capacity
  · rintro ⟨cap, one⟩
    exact weak_of_balanced C (attain C hm cap one)

theorem balanced_iff (hm : 0 < m) : Balanced C n m k ↔ n ≤ 2*k + 3 ∧ (m = 1 → n ≤ k+1) :=
  ⟨fun h => (possible_iff C hm).mp (weak_of_balanced C h),
   fun h => attain C hm h.1 h.2⟩


/-- Welfare includes the designer, so the two monetary transfers cancel. -/
def welfare (P : Protocol A m) (b s : Nat) : Nat :=
  if P.trade (P.B b) (P.S s) then b else s

/-- Pointwise welfare dominance by a single binary posted-price mechanism,
even when the original protocol had more messages and kept a surplus. -/
theorem Valid.dominated {C : Currency A} (h : Valid C P n) :
    ∃ Q : Protocol A 2, Valid C Q n ∧ (∀ x y, Q.receipt x y = Q.charge x y) ∧
      ∀ b s, b < n → s < n → welfare P b s ≤ welfare Q b s := by
  obtain ⟨price, covers⟩ := h.cover
  refine ⟨post C (by decide : 0 < 2) price, post_valid C _ _, fun _ _ => rfl, ?_⟩
  intro b s hb hs
  specialize covers b s hb hs
  simp only [welfare, post, decide_eq_true_eq, vote_iff]
  split
  · obtain ⟨l, r⟩ := covers (by assumption)
    split <;> omega
  · split <;> omega

/-- Natural subtraction truncates at zero, covering empty and singleton grids. -/
def optimum (n m : Nat) := if m = 1 then n - 1 else (n - 2) / 2

theorem frontier (hm : 0 < m) :
    (Possible C n m k ↔ optimum n m ≤ k) ∧
    (Balanced C n m k ↔ optimum n m ≤ k) := by
  rw [possible_iff C hm, balanced_iff C hm]
  unfold optimum
  split <;> constructor <;> constructor <;> intro h <;> omega

example : Balanced ticks 101 2 49 ∧ ¬ Possible ticks 101 1000 48 := by
  rw [(frontier ticks (by decide : 0 < 2)).2, (frontier ticks (by decide : 0 < 1000)).1]
  decide

example : Balanced ticks 101 1 100 ∧ ¬ Possible ticks 101 1 99 := by
  rw [(frontier ticks (by decide : 0 < 1)).2, (frontier ticks (by decide : 0 < 1)).1]
  decide

example : Balanced ticks 3 2 0 ∧ ¬ Possible ticks 4 2 0 := by
  rw [(frontier ticks (by decide : 0 < 2)).2, (frontier ticks (by decide : 0 < 2)).1]
  decide

end Trade.Budget

#print axioms Trade.Budget.Valid.cross
#print axioms Trade.Budget.Valid.cover
#print axioms Trade.Budget.Valid.dominated
#print axioms Trade.Budget.post_valid
#print axioms Trade.Budget.possible_iff
#print axioms Trade.Budget.balanced_iff
#print axioms Trade.Budget.frontier
