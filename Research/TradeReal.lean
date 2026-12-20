/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Mechanism.Core.DeterministicIC
public import MathEconLib.Mechanism.Core.SolutionConcepts
public import MathEconLib.Mechanism.Core.Comap
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.Order

/-!
# Binary posted prices for bilateral trade

The buyer (true) and seller (false) have values in Fin n. The outcome true
means trade. Values are relative to retaining the initial endowment.
Signed real transfers may differ even at outcomes without trade.
-/

@[expose] public noncomputable section
namespace MathEconLib.Mechanism.BilateralTrade

variable {n m : ℕ}

/-- Both parties have the same finite alphabet. -/
abbrev Grid (n : ℕ) := fun _ : Bool ↦ Fin n

/-- Values before signed real transfers, relative to no trade. -/
def env (n : ℕ) : QuasilinearEnvironment Bool (Grid n) Bool :=
  .ofPrivate fun i t o ↦ if o then (if i then (t.val : ℝ) else -(t.val : ℝ)) else 0

/-- Quasilinear preference on complete consequences. -/
def pref (n : ℕ) (i : Bool) (θ : Profile (Grid n)) (a b : Bool × (Bool → ℝ)) : Prop :=
  (env n).value i θ a.1 + a.2 i ≤ (env n).value i θ b.1 + b.2 i

/-- A profile with buyer message x and seller message y. -/
def pair {α : Type} (x y : α) (i : Bool) := if i then x else y

variable (M : MathEconLib.Mechanism Bool (Grid m) Bool) (σ : ∀ i, Grid n i → Grid m i)

/-- Full message-space dominance implies direct DSIC after precomposition. -/
theorem dsic_comap (h : M.IsDSICWith (pref n) σ) :
    DirectMechanism.IsDSIC (env n) (M.comap σ) := by
  intro i θ r
  have hi := (M.isDSICWith_iff _ _).mp h θ i (fun j ↦ σ j (r j))
  have e : Function.update (fun j ↦ σ j (r j)) i (σ i (θ i)) =
      fun j ↦ σ j (Function.update r i (θ i) j) := by
    funext j
    by_cases hij : j = i
    · subst j; simp
    · simp [hij]
  rw [e] at hi
  exact hi

variable (D : DirectMechanism Bool (Grid n) Bool)

/-- Two trades at (b,s) and (d,t) imply t ≤ b, even when (d,s) refuses. -/
theorem cross (ic : DirectMechanism.IsDSIC (env n) D)
    (ir : DirectMechanism.IsExPostIR (env n) D) (nd : D.IsNoDeficit)
    {b s d t : Fin n} (u : D.outcome (pair b s) = true) (v : D.outcome (pair d t) = true) :
    t.val ≤ b.val := by
  have l := ic true (pair d s) (pair b s)
  have r := ic false (pair d s) (pair d t)
  have eb : Function.update (pair b s : Profile (Grid n)) true d = pair d s := by
    funext i; cases i <;> simp [pair]
  have es : Function.update (pair d t : Profile (Grid n)) false s = pair d s := by
    funext i; cases i <;> simp [pair]
  change (env n).utility D true (pair d s) (pair b s) ≤
    (env n).utility D true (pair d s) (Function.update (pair b s) true d) at l
  change (env n).utility D false (pair d s) (pair d t) ≤
    (env n).utility D false (pair d s) (Function.update (pair d t) false s) at r
  rw [eb] at l
  rw [es] at r
  have a := ir true (pair b s)
  have z := ir false (pair d t)
  have f := ir false (pair d s)
  have g := ir true (pair d t)
  have q := nd (pair d s)
  have w := nd (pair d t)
  rw [Fintype.sum_bool] at q w
  apply (Nat.cast_le (α := ℝ)).mp
  cases e : D.outcome (pair d s) <;>
    simp only [QuasilinearEnvironment.utility, env, QuasilinearEnvironment.value_ofPrivate,
      u, v, e, Bool.false_eq_true, ↓reduceIte] at l r a z f g <;>
    simp only [pair, Bool.false_eq_true, ↓reduceIte] at l r a z f g q w <;> linarith

/-- One price covers every trade of the direct mechanism. -/
theorem cover (ic : DirectMechanism.IsDSIC (env n) D)
    (ir : DirectMechanism.IsExPostIR (env n) D) (nd : D.IsNoDeficit) :
    ∃ p : ℕ, ∀ θ, D.outcome θ = true → (θ false).val ≤ p ∧ p ≤ (θ true).val := by
  classical
  let sellers := Finset.univ.filter (fun s : Fin n ↦ ∃ b, D.outcome (pair b s) = true)
  by_cases h : sellers.Nonempty
  · obtain ⟨t, ht, hi⟩ := sellers.exists_max_image Fin.val h
    obtain ⟨d, v⟩ := (Finset.mem_filter.mp ht).2
    refine ⟨t.val, fun θ u ↦ ?_⟩
    have e : pair (θ true) (θ false) = θ := by funext i; cases i <;> rfl
    rw [← e] at u
    exact ⟨hi _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, θ true, u⟩), cross D ic ir nd u v⟩
  · refine ⟨0, fun θ u ↦ False.elim (h ⟨θ false, ?_⟩)⟩
    have e : pair (θ true) (θ false) = θ := by funext i; cases i <;> rfl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, θ true, by rw [e]; exact u⟩

/-- Message 1 accepts. When m = 1 only rejection is available. -/
def vote (hm : 0 < m) (a : Prop) [Decidable a] : Fin m :=
  ⟨if 1 < m ∧ a then 1 else 0, by split <;> omega⟩

private theorem vote_iff (hm : 0 < m) (a : Prop) [Decidable a] :
    (vote hm a).val = 1 ↔ 1 < m ∧ a := by simp [vote]

/-- Accept all weakly beneficial prices, including ties. -/
def accept (n : ℕ) (hm : 0 < m) (p : ℕ) (i : Bool) (t : Grid n i) : Grid m i :=
  vote hm (if i then p ≤ t.val else t.val ≤ p)

/-- Both transfer amounts are fixed at the posted price on trade and zero otherwise. -/
def posted (m p : ℕ) : MathEconLib.Mechanism Bool (Grid m) Bool where
  outcome a := decide ((a true).val = 1 ∧ (a false).val = 1)
  transfer i a := if (a true).val = 1 ∧ (a false).val = 1 then
    (if i then -(p : ℝ) else (p : ℝ)) else 0

theorem posted_balanced (m p : ℕ) : (posted m p).IsBudgetBalanced := by
  intro a
  rw [Fintype.sum_bool]
  simp only [posted, Bool.false_eq_true, ↓reduceIte]
  split <;> simp

private theorem utility_posted (i : Bool) (θ : Profile (Grid n)) (a : Profile (Grid m)) (p : ℕ) :
    (env n).utility (posted m p) i θ a =
      if (a true).val = 1 ∧ (a false).val = 1 then
        (if i then ((θ i).val : ℝ) - p else (p : ℝ) - (θ i).val) else 0 := by
  simp only [QuasilinearEnvironment.utility, env, QuasilinearEnvironment.value_ofPrivate,
    posted, decide_eq_true_eq]
  split
  · split <;> linarith
  · simp

/-- The intended votes are dominant against every opposing action. -/
theorem posted_dsic (n : ℕ) (hm : 0 < m) (p : ℕ) :
    (posted m p).IsDSICWith (pref n) (accept n hm p) := by
  rw [isDSICWith_iff]
  intro θ i a
  change (env n).utility (posted m p) i θ a ≤
    (env n).utility (posted m p) i θ (Function.update a i (accept n hm p i (θ i)))
  rw [utility_posted, utility_posted]
  cases i <;> simp [accept, vote_iff] <;>
    split_ifs <;> first | exact le_rfl | apply sub_nonpos.mpr; exact Nat.cast_le.mpr (by omega)
                        | apply sub_nonneg.mpr; exact Nat.cast_le.mpr (by omega)

/-- Prescribed play gives nonnegative utility relative to the initial endowment. -/
theorem posted_ir (n : ℕ) (hm : 0 < m) (p : ℕ) :
    DirectMechanism.IsExPostIR (env n) ((posted m p).comap (accept n hm p)) := by
  intro i θ
  change 0 ≤ (env n).utility (posted m p) i θ (fun j ↦ accept n hm p j (θ j))
  rw [utility_posted]
  simp only [accept, vote_iff, Bool.false_eq_true, ↓reduceIte]
  split
  · cases i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> apply sub_nonneg.mpr <;>
      exact Nat.cast_le.mpr (by omega)
  · exact le_rfl

theorem posted_trade (hm : 0 < m) (p : ℕ) (θ : Profile (Grid n)) :
    ((posted m p).comap (accept n hm p)).outcome θ = true ↔
      1 < m ∧ (θ false).val ≤ p ∧ p ≤ (θ true).val := by
  simp [posted, accept, vote_iff]
  tauto

private theorem gains (θ : Profile (Grid n)) (o : Bool) :
    (env n).totalValue θ o =
      if o then ((θ true).val : ℝ) - (θ false).val else 0 := by
  rw [QuasilinearEnvironment.totalValue, Fintype.sum_bool]
  cases o <;> simp [env, sub_eq_add_neg]

/-- A binary posted price weakly improves total welfare at every true profile. -/
theorem dominated (ic : M.IsDSICWith (pref n) σ)
    (ir : DirectMechanism.IsExPostIR (env n) (M.comap σ)) (nd : M.IsNoDeficit) :
    ∃ p : ℕ, (posted 2 p).IsBudgetBalanced ∧
      (posted 2 p).IsDSICWith (pref n) (accept n (by decide : 0 < 2) p) ∧
      DirectMechanism.IsExPostIR (env n) ((posted 2 p).comap (accept n (by decide) p)) ∧
      ∀ θ, (env n).totalValue θ ((M.comap σ).outcome θ) ≤
        (env n).totalValue θ (((posted 2 p).comap (accept n (by decide) p)).outcome θ) := by
  have no : (M.comap σ).IsNoDeficit := fun a ↦ nd (fun i ↦ σ i (a i))
  obtain ⟨p, h⟩ := cover _ (dsic_comap M σ ic) ir no
  refine ⟨p, posted_balanced _ _, posted_dsic _ _ _, posted_ir _ _ _, fun θ ↦ ?_⟩
  simp only [gains, posted_trade]
  specialize h θ
  split
  · obtain ⟨l,r⟩ := h (by assumption)
    rw [ite_eq_left (by omega)]
  · split
    · exact sub_nonneg.mpr (Nat.cast_le.mpr (by omega))
    · exact le_rfl

/-- Every alternative allocation gains at most k ticks over prescribed play. -/
def LossLE (k : ℕ) : Prop :=
  ∀ θ o, (env n).totalValue θ o ≤ (env n).totalValue θ (D.outcome θ) + (k : ℝ)

/-- The welfare test at an arbitrary profile, in grid units. -/
theorem loss_iff (k : ℕ) :
    LossLE D k ↔ ∀ θ, if D.outcome θ then (θ false).val ≤ (θ true).val + k
      else (θ true).val ≤ (θ false).val + k := by
  constructor
  · intro h θ
    have a := h θ true
    have b := h θ false
    cases e : D.outcome θ <;>
      simp only [gains, e, Bool.false_eq_true, ↓reduceIte] at a b ⊢ <;>
      apply (Nat.cast_le (α := ℝ)).mp <;> rw [Nat.cast_add] <;> linarith
  · intro h θ o
    specialize h θ
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
    cases e : D.outcome θ <;>
      simp only [gains, e, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
      have h' := (Nat.cast_le (α := ℝ)).mpr h <;>
      rw [Nat.cast_add] at h' <;> split <;> linarith

/-- Feasibility with a budget restriction on the original message mechanism. -/
def Feasible (n m k : ℕ) (budget : MathEconLib.Mechanism Bool (Grid m) Bool → Prop) : Prop :=
  ∃ (P : MathEconLib.Mechanism Bool (Grid m) Bool) (τ : ∀ i, Grid n i → Grid m i),
    P.IsDSICWith (pref n) τ ∧ DirectMechanism.IsExPostIR (env n) (P.comap τ) ∧
    budget P ∧ LossLE (P.comap τ) k

/-- Two disjoint intervals of mandatory trade contradict the crossed-profile bound. -/
theorem capacity {k : ℕ} (h : Feasible n m k (·.IsNoDeficit)) : n ≤ 2 * k + 3 := by
  obtain ⟨P, τ, ic, ir, nd, loss⟩ := h
  have no : (P.comap τ).IsNoDeficit := fun a ↦ nd (fun i ↦ τ i (a i))
  have force : ∀ b s : Fin n, s.val + k < b.val →
      (P.comap τ).outcome (pair b s) = true := by
    intro b s gap
    have hl := (loss_iff _ _).mp loss (pair b s)
    split at hl
    · assumption
    · change b.val ≤ s.val + k at hl
      omega
  by_contra bad
  have a := force ⟨k+1, by omega⟩ ⟨0, by omega⟩ (by simp)
  have b := force ⟨2*k+3, by omega⟩ ⟨k+2, by omega⟩ (by simp; omega)
  have c := cross _ (dsic_comap _ _ ic) ir no a b
  simp at c

/-- With one message the two extreme profiles induce the same outcome. -/
theorem one_bound {k : ℕ} (h : Feasible n 1 k (·.IsNoDeficit)) : n ≤ k + 1 := by
  obtain ⟨P, τ, _, _, _, loss⟩ := h
  by_contra bad
  let lo : Fin n := ⟨0, by omega⟩
  let hi : Fin n := ⟨k+1, by omega⟩
  have a := (loss_iff _ _).mp loss (pair lo hi)
  have b := (loss_iff _ _).mp loss (pair hi lo)
  have e : (P.comap τ).outcome (pair lo hi) = (P.comap τ).outcome (pair hi lo) := by
    apply congrArg P.outcome
    exact Subsingleton.elim _ _
  rw [e] at a
  split at a
  · change k+1 ≤ 0+k at a
    omega
  · rw [ite_eq_right (by assumption)] at b
    change k+1 ≤ 0+k at b
    omega

/-- Minimum worst-case loss in ticks, with natural subtraction. -/
def optimum (n m : ℕ) := if m = 1 then n - 1 else (n - 2) / 2

/-- One price attains the lower bound while returning all payments to the seller. -/
theorem attain {k : ℕ} (hm : 0 < m) (h : optimum n m ≤ k) :
    Feasible n m k (·.IsBudgetBalanced) := by
  refine ⟨posted m (k+1), accept n hm (k+1), posted_dsic _ _ _, posted_ir _ _ _,
    posted_balanced _ _, (loss_iff _ _).mpr ?_⟩
  intro θ
  simp only [posted_trade]
  unfold optimum at h
  split at h <;> split <;> omega

/-- Exact welfare frontier for weak and strong budget balance on the same grid. -/
theorem frontier (n m k : ℕ) (hm : 0 < m) :
    (Feasible n m k (·.IsNoDeficit) ↔ optimum n m ≤ k) ∧
    (Feasible n m k (·.IsBudgetBalanced) ↔ optimum n m ≤ k) := by
  have lower : Feasible n m k (·.IsNoDeficit) → optimum n m ≤ k := by
    intro h
    unfold optimum
    split
    · subst m
      have := one_bound h
      omega
    · have := capacity h
      omega
  have weaken : Feasible n m k (·.IsBudgetBalanced) → Feasible n m k (·.IsNoDeficit) := by
    rintro ⟨P, τ, ic, ir, bb, hl⟩
    exact ⟨P, τ, ic, ir, bb.isNoDeficit, hl⟩
  exact ⟨⟨lower, fun h ↦ weaken (attain hm h)⟩, ⟨fun h ↦ lower (weaken h), attain hm⟩⟩

end MathEconLib.Mechanism.BilateralTrade
end
