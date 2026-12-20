/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import Std

/-!
# Simultaneous communication and worst-case gains from trade

A buyer and seller each send one of m messages. Trade gives welfare b and
no trade gives welfare s. Values are integer ticks in [0,n). No prior,
incentives, transfers or monotonicity assumptions enter the lower bound.
See Blumrosen, Nisan and Segal (2007), Theorem 3.1, for the related
priority auction under an expected welfare objective.
-/
namespace Trade

/-- Every decision loses at most k ticks against the efficient allocation.
The encoders are total on naturals for convenience. Only inputs below n matter. -/
def Feasible (n m k : Nat) : Prop :=
  ∃ (B S : Nat → Fin m) (D : Fin m → Fin m → Bool),
    ∀ b s, b < n → s < n →
      if D (B b) (S s) then s ≤ b + k else b ≤ s + k

-- Standalone substitute for Fintype.card_le_of_injective.
private theorem count {n m : Nat} (f : Nat → Nat)
    (bound : ∀ i < n, f i < m)
    (sep : ∀ i j, i < j → j < n → f i ≠ f j) : n ≤ m := by
  induction n generalizing m f with
  | zero => omega
  | succ n ih =>
    have hn := bound n (by omega)
    let g := fun i => if f i < f n then f i else f i - 1
    suffices n ≤ m - 1 by omega
    apply ih g
    · intro i hi
      have := bound i (by omega)
      have := sep i n hi (by omega)
      unfold g
      split <;> omega
    · intro i j hij hj
      have := sep i n (by omega) (by omega)
      have := sep j n hj (by omega)
      have := sep i j hij (by omega)
      unfold g
      split <;> split <;> omega

/-- A diagonal trade needs a fresh buyer message. A diagonal refusal needs
a fresh seller message. The first point uses both, hence the extra slot. -/
private theorem fresh {m r : Nat} (B S : Nat → Fin m) (D : Fin m → Fin m → Bool)
    (cross : ∀ i j, i < j → j < r →
      D (B i) (S j) = false ∧ D (B j) (S i) = true) :
    r + 1 ≤ 2 * m := by
  let f : Nat → Nat
    | 0 => if D (B 0) (S 0) then m + (S 0).val else (B 0).val
    | i + 1 => if D (B i) (S i) then (B i).val else m + (S i).val
  apply count f
  · intro i _
    cases i <;> simp only [f] <;> split <;> omega
  · intro i j hij hj
    cases j with
    | zero => omega
    | succ j =>
      have hb : ∀ t < j, D (B j) (S j) = true → (B t).val ≠ (B j).val := by
        intro t ht h e
        have he := (cross t j ht (by omega)).1
        rw [Fin.ext e, h] at he
        contradiction
      have hs : ∀ t < j, D (B j) (S j) ≠ true → (S t).val ≠ (S j).val := by
        intro t ht h e
        have he := (cross t j ht (by omega)).2
        rw [Fin.ext e] at he
        exact h he
      cases i with
      | zero =>
        by_cases h : j = 0
        · subst j
          simp only [f]
          split <;> omega
        · specialize hb 0 (by omega)
          specialize hs 0 (by omega)
          simp only [f]
          split <;> split <;> grind
      | succ i =>
        specialize hb i (by omega)
        specialize hs i (by omega)
        simp only [f]
        split <;> split <;> grind

/-- Sharp necessary size bound for arbitrary deterministic simultaneous protocols. -/
theorem Feasible.capacity {n m k : Nat} (h : Feasible n m k) :
    n ≤ (2 * m - 1) * (k + 1) := by
  obtain ⟨B, S, D, ok⟩ := h
  apply Nat.le_of_not_lt
  intro bad
  let x := fun i => i * (k + 1)
  have hx : ∀ i < 2 * m, x i < n := by
    intro i hi
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (show i ≤ 2 * m - 1 by omega))
      (by omega)
  suffices 2 * m + 1 ≤ 2 * m by omega
  apply fresh (fun i => B (x i)) (fun i => S (x i)) D
  intro i j hij hj
  have gap : x i + k < x j := by
    have := Nat.mul_le_mul_right (k + 1) hij
    rw [Nat.succ_mul] at this
    unfold x
    omega
  have hi := hx i (by omega)
  have hj' := hx j hj
  have a := ok (x i) (x j) hi hj'
  have b := ok (x j) (x i) hj' hi
  split at a <;> split at b <;> simp_all <;> omega

def buyer (k m b : Nat) := min (b / (k + 1) / 2) (m - 1)
def seller (k m s : Nat) := min ((s / (k + 1) + 1) / 2) (m - 1)

/-- Stagger the buyer and seller thresholds by one block and trade on equal messages. -/
theorem feasible_of_capacity {n m k : Nat} (hm : 0 < m)
    (cap : n ≤ (2 * m - 1) * (k + 1)) : Feasible n m k := by
  let q := fun i => i / (k + 1)
  have small : ∀ i < n, q i < 2 * m - 1 := by
    intro i hi
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < k + 1)).2 (Nat.lt_of_lt_of_le hi cap)
  let B := fun i => (⟨buyer k m i, by unfold buyer; omega⟩ : Fin m)
  let S := fun i => (⟨seller k m i, by unfold seller; omega⟩ : Fin m)
  have close : ∀ i j, q i ≤ q j → i ≤ j + k := by
    intro i j h
    have a := Nat.lt_mul_div_succ i (by omega : 0 < k + 1)
    rw [Nat.mul_succ] at a
    have b := Nat.le_trans (Nat.mul_le_mul_left (k + 1) h) (Nat.mul_div_le j (k + 1))
    unfold q at b
    omega
  refine ⟨B, S, fun x y => decide (y.val ≤ x.val), ?_⟩
  intro b s hb hs
  have := small b hb
  have := small s hs
  simp only [B, S, decide_eq_true_eq]
  unfold buyer seller q at *
  split <;> apply close <;> omega

/-- Exact minimax feasibility frontier, including zero loss and a single message. -/
theorem feasible_iff (n m k : Nat) (hm : 0 < m) :
    Feasible n m k ↔ n ≤ (2 * m - 1) * (k + 1) :=
  ⟨Feasible.capacity, feasible_of_capacity hm⟩


/-- A common encoding requires that both parties report the same value identically. -/
def Common (n m k : Nat) : Prop :=
  ∃ (E : Nat → Fin m) (D : Fin m → Fin m → Bool),
    ∀ b s, b < n → s < n →
      if D (E b) (E s) then s ≤ b + k else b ≤ s + k

theorem Common.capacity {n m k : Nat} (h : Common n m k) : n ≤ m * (k + 1) := by
  obtain ⟨E, D, ok⟩ := h
  apply Nat.le_of_not_lt
  intro bad
  let x := fun i => i * (k + 1)
  have hx : ∀ i < m + 1, x i < n := by
    intro i hi
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (show i ≤ m by omega))
      (by omega)
  suffices m + 1 ≤ m by omega
  apply count (fun i => (E (x i)).val) (fun i _ => (E (x i)).isLt)
  intro i j hij hj e
  have gap : x i + k < x j := by
    have := Nat.mul_le_mul_right (k + 1) hij
    rw [Nat.succ_mul] at this
    unfold x
    omega
  have hi := hx i (by omega)
  have hj' := hx j hj
  have a := ok (x i) (x j) hi hj'
  have b := ok (x j) (x i) hj' hi
  rw [Fin.ext e] at a b
  split at a <;> simp_all <;> omega

theorem common_of_capacity {n m k : Nat} (hm : 0 < m)
    (cap : n ≤ m * (k + 1)) : Common n m k := by
  let q := fun i => i / (k + 1)
  have small : ∀ i < n, q i < m := by
    intro i hi
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < k + 1)).2 (Nat.lt_of_lt_of_le hi cap)
  let B := fun i => (⟨min (q i) (m - 1), by omega⟩ : Fin m)
  have close : ∀ i j, q i ≤ q j → i ≤ j + k := by
    intro i j h
    have a := Nat.lt_mul_div_succ i (by omega : 0 < k + 1)
    rw [Nat.mul_succ] at a
    have b := Nat.le_trans (Nat.mul_le_mul_left (k + 1) h) (Nat.mul_div_le j (k + 1))
    unfold q at b
    omega
  refine ⟨B, fun x y => decide (y.val ≤ x.val), ?_⟩
  intro b s hb hs
  have := small b hb
  have := small s hs
  simp only [B, decide_eq_true_eq]
  split <;> apply close <;> omega

/-- Exact frontier under a common encoding, even for unrestricted decision rules. -/
theorem common_iff (n m k : Nat) (hm : 0 < m) :
    Common n m k ↔ n ≤ m * (k + 1) :=
  ⟨Common.capacity, common_of_capacity hm⟩

example : Feasible 101 4 14 ∧ ¬ Feasible 101 4 13 ∧ Common 101 4 25 ∧ ¬ Common 101 4 24 := by
  simp only [feasible_iff _ _ _ (by decide : 0 < 4), common_iff _ _ _ (by decide : 0 < 4)]
  decide

/-!
# Critical prices for the staggered protocol

The designer may subsidize trade. Utilities are relative to retaining the
initial endowment. Off trade both transfers are zero.
-/
def buyerGain (k b x y : Nat) : Int :=
  if y ≤ x then (b : Int) - ↑((2 * y) * (k + 1)) else 0

def sellerGain (k s x y : Nat) : Int :=
  if y ≤ x then (↑((2 * x + 1) * (k + 1)) : Int) - s else 0

/-- Against any seller message, the prescribed message is individually
rational and weakly dominates every alternative. -/
theorem buyer_best {k m b y : Nat} (hy : y < m) (x : Nat) :
    0 ≤ buyerGain k b (buyer k m b) y ∧
    buyerGain k b x y ≤ buyerGain k b (buyer k m b) y := by
  have cut : y ≤ buyer k m b ↔ (2 * y) * (k + 1) ≤ b := by
    rw [← Nat.le_div_iff_mul_le (by omega : 0 < k + 1)]
    unfold buyer
    omega
  unfold buyerGain
  split <;> split <;> omega

/-- Against any buyer message, the prescribed message is individually
rational and weakly dominates every alternative on the feasible grid. -/
theorem seller_best {k m s x : Nat} (hs : s < (2 * m - 1) * (k + 1))
    (hx : x < m) (y : Nat) :
    0 ≤ sellerGain k s x (seller k m s) ∧
    sellerGain k s x y ≤ sellerGain k s x (seller k m s) := by
  have h := (Nat.div_lt_iff_lt_mul (by omega : 0 < k + 1)).2 hs
  have cut : seller k m s ≤ x ↔ s < (2 * x + 1) * (k + 1) := by
    rw [← Nat.div_lt_iff_lt_mul (by omega : 0 < k + 1)]
    unfold seller
    omega
  unfold sellerGain
  split <;> split <;> omega

end Trade

#print axioms Trade.feasible_iff
#print axioms Trade.common_iff
#print axioms Trade.buyer_best
#print axioms Trade.seller_best
