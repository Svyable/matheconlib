/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Optimization.FiniteLP
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fixed-action participation under lossy capped transfers

A node starts with a gross gain relative to disagreement. A directed payment costs its sender
the payment and delivers a fraction to its receiver. Each edge has a capacity. A common
nonnegative top-up per agent to the gross gains may repair infeasible participation.
For the directed economic interpretation, assume each delivery fraction lies in [0, 1];
the linear accounting identities themselves permit arbitrary real coefficients. The common
scalar m is not an aggregate pool (total top-up is the number of agents times m).
The attained minimum
top-up equals the largest normalized nonnegative node-price deficit after charging each edge
its exact support over the capacity interval.

This is a generalized-flow linear accounting certificate with possible loss, not a lossless
network max-flow theorem or a behavioral bargaining model. It uses native finite LP strong
duality and is related to the bilateral Coase case.
-/

@[expose] public noncomputable section

namespace MathEconLib.Competition.TransferParticipation

open MathEconLib.Optimization.FiniteLP

variable {I E : Type*} [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]

/-- Net contribution of one unit of a directed transfer. Self-edges are allowed. -/
def incidence (src dst : E → I) (η : E → ℝ) : Matrix I E ℝ :=
  fun i e ↦ (if dst e = i then η e else 0) - (if src e = i then 1 else 0)

/-- Fixed-action participation with a common top-up and bounded payment amounts. -/
def Pays (B : Matrix I E ℝ) (g : I → ℝ) (C : E → ℝ) (m : ℝ) (x : E → ℝ) : Prop :=
  0 ≤ m ∧ (∀ e, 0 ≤ x e ∧ x e ≤ C e) ∧ ∀ i, 0 ≤ g i + m + (B.mulVec x) i

/-- Maximum weighted gain achievable on one unit-capacity edge. -/
def edgeCharge (B : Matrix I E ℝ) (p : I → ℝ) (e : E) : ℝ :=
  max ((B.transpose.mulVec p) e) 0

/-- Weighted participation deficit after the exact capped edge charges. -/
def bill (B : Matrix I E ℝ) (g : I → ℝ) (C : E → ℝ) (p : I → ℝ) : ℝ :=
  dotProduct g p + dotProduct C (edgeCharge B p)

omit [Fintype E] [DecidableEq E] in
/-- The edge price is the delivered destination value minus the sender's price, clipped at
zero. The formula allows zero delivery and self-edges without extra conventions. -/
theorem edgeCharge_incidence (src dst : E → I) (η : E → ℝ) (p : I → ℝ) (e : E) :
    edgeCharge (incidence src dst η) p e = max (η e * p (dst e) - p (src e)) 0 := by
  unfold edgeCharge
  congr 1
  simp [incidence, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, ite_mul]

private def phaseMatrix (B : Matrix I E ℝ) : Matrix (I ⊕ E) (E ⊕ Unit) ℝ :=
  fun r j ↦ match r, j with
  | .inl i, .inl e => -B i e
  | .inl _, .inr _ => -1
  | .inr e, .inl k => if k = e then 1 else 0
  | .inr _, .inr _ => 0

private def phaseObjective : E ⊕ Unit → ℝ := Sum.elim (fun _ ↦ 0) (fun _ ↦ -1)

omit [DecidableEq E] in
private theorem phaseObjective_eq (x : E ⊕ Unit → ℝ) :
    dotProduct phaseObjective x = -x (.inr ()) := by
  simp [phaseObjective, dotProduct, Fintype.sum_sum_type]

omit [Fintype I] [DecidableEq I] in
private theorem phaseFeasible_iff (B : Matrix I E ℝ) (g : I → ℝ) (C : E → ℝ)
    (x : E ⊕ Unit → ℝ) :
    Feasible (phaseMatrix B) (Sum.elim g C) x ↔
      Pays B g C (x (.inr ())) (fun e ↦ x (.inl e)) := by
  have node (i : I) : ((phaseMatrix B).mulVec x) (.inl i) =
      -(B.mulVec (fun e ↦ x (.inl e))) i - x (.inr ()) := by
    simp [phaseMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.sum_neg_distrib]
    ring
  have edge (e : E) : ((phaseMatrix B).mulVec x) (.inr e) = x (.inl e) := by
    simp [phaseMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, ite_mul]
  constructor
  · intro h
    refine ⟨h.1 _, fun e ↦ ⟨h.1 _, ?_⟩, fun i ↦ ?_⟩
    · have he := h.2 (.inr e)
      rwa [edge] at he
    · have hi := h.2 (.inl i)
      rw [node] at hi
      change -(B.mulVec (fun e ↦ x (.inl e))) i - x (.inr ()) ≤ g i at hi
      linarith
  · intro h
    refine ⟨fun j ↦ ?_, fun r ↦ ?_⟩
    · cases j with
      | inl e => exact (h.2.1 e).1
      | inr u => cases u; exact h.1
    · cases r with
      | inl i => rw [node]; change _ ≤ g i; linarith [h.2.2 i]
      | inr e => rw [edge]; exact (h.2.1 e).2

omit [DecidableEq I] in
private theorem phaseCovers_iff (B : Matrix I E ℝ) (u : I ⊕ E → ℝ) :
    Covers (phaseMatrix B) phaseObjective u ↔
      (∀ i, 0 ≤ u (.inl i)) ∧ (∑ i, u (.inl i)) ≤ 1 ∧
        ∀ e, edgeCharge B (fun i ↦ u (.inl i)) e ≤ u (.inr e) := by
  have edge (e : E) : ((phaseMatrix B).transpose.mulVec u) (.inl e) =
      -(B.transpose.mulVec (fun i ↦ u (.inl i))) e + u (.inr e) := by
    simp [phaseMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Finset.sum_neg_distrib, ite_mul]
  have top : ((phaseMatrix B).transpose.mulVec u) (.inr ()) = -(∑ i, u (.inl i)) := by
    simp [phaseMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.sum_neg_distrib]
  constructor
  · intro h
    refine ⟨fun i ↦ h.1 _, ?_, fun e ↦ ?_⟩
    · have ht := h.2 (.inr ())
      rw [top] at ht
      change -1 ≤ _ at ht
      linarith
    · have he := h.2 (.inl e)
      rw [edge] at he
      change 0 ≤ _ at he
      exact max_le (by linarith) (h.1 _)
  · rintro ⟨hp, hs, he⟩
    refine ⟨fun r ↦ ?_, fun j ↦ ?_⟩
    · cases r with
      | inl i => exact hp i
      | inr e => exact (le_max_right _ _).trans (he e)
    · cases j with
      | inl e =>
        rw [edge]
        change 0 ≤ _
        have hh := (le_max_left _ _).trans (he e)
        unfold edgeCharge at he
        linarith
      | inr u =>
        cases u
        rw [top]
        change -1 ≤ _
        linarith

omit [DecidableEq I] [DecidableEq E] in
/-- Any normalized nonnegative node prices give a valid lower bound on the common top-up. -/
theorem topup_lower_bound {B : Matrix I E ℝ} {g : I → ℝ} {C : E → ℝ} {m : ℝ} {x : E → ℝ}
    (hx : Pays B g C m x) (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i ≤ 1) :
    -bill B g C p ≤ m := by
  classical
  let y : E ⊕ Unit → ℝ := Sum.elim x (fun _ ↦ m)
  let u : I ⊕ E → ℝ := Sum.elim p (edgeCharge B p)
  have hy : Feasible (phaseMatrix B) (Sum.elim g C) y :=
    (phaseFeasible_iff B g C y).2 hx
  have hu : Covers (phaseMatrix B) phaseObjective u :=
    (phaseCovers_iff B u).2 ⟨hp, hs, fun _ ↦ le_rfl⟩
  have hw := weak hy hu
  rw [phaseObjective_eq] at hw
  change -m ≤ dotProduct (Sum.elim g C) u at hw
  unfold bill dotProduct
  simp [u, dotProduct, Fintype.sum_sum_type] at hw
  linarith

omit [DecidableEq I] [DecidableEq E] in
/-- Strong duality identifies an attained least top-up with an attained matching node-price
certificate. Cap prices may be replaced by the exact edge-support charge. -/
theorem exists_exact_topup (B : Matrix I E ℝ) (g : I → ℝ) (C : E → ℝ)
    (hC : ∀ e, 0 ≤ C e) :
    ∃ m x p, Pays B g C m x ∧ (∀ i, 0 ≤ p i) ∧ (∑ i, p i) ≤ 1 ∧
      m = -bill B g C p := by
  classical
  let M := ∑ i, |g i|
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  let y : E ⊕ Unit → ℝ := Sum.elim (fun _ ↦ 0) (fun _ ↦ M)
  have hy : Feasible (phaseMatrix B) (Sum.elim g C) y := by
    apply (phaseFeasible_iff B g C y).2
    refine ⟨hM, fun e ↦ ⟨le_rfl, hC e⟩, fun i ↦ ?_⟩
    have hi : |g i| ≤ M := Finset.single_le_sum (fun j _ ↦ abs_nonneg (g j)) (Finset.mem_univ i)
    change 0 ≤ g i + M + (B.mulVec (fun _ ↦ 0)) i
    simp only [Matrix.mulVec, dotProduct, mul_zero, Finset.sum_const_zero, add_zero]
    linarith [neg_abs_le (g i)]
  obtain ⟨y', u, hf, hd, eq⟩ := strong (c := phaseObjective) hy
    ⟨0, fun z hz ↦ by rw [phaseObjective_eq]; exact neg_nonpos.mpr (hz.1 _)⟩
  let p : I → ℝ := fun i ↦ u (.inl i)
  have hdual := (phaseCovers_iff B u).1 hd
  have hp : ∀ i, 0 ≤ p i := hdual.1
  have hs : ∑ i, p i ≤ 1 := hdual.2.1
  have hx := (phaseFeasible_iff B g C y').1 hf
  have hlo := topup_lower_bound hx p hp hs
  have hbill : bill B g C p ≤ dotProduct (Sum.elim g C) u := by
    simp only [bill, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    apply add_le_add le_rfl
    exact Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left (hdual.2.2 e) (hC e)
  rw [phaseObjective_eq] at eq
  exact ⟨_, _, p, hx, hp, hs, by linarith⟩

omit [DecidableEq I] [DecidableEq E] in
/-- Joint participation without aid is possible exactly when every normalized nonnegative
node-price certificate has a nonnegative bill. -/
theorem exists_payments_iff (B : Matrix I E ℝ) (g : I → ℝ) (C : E → ℝ)
    (hC : ∀ e, 0 ≤ C e) :
    (∃ x, Pays B g C 0 x) ↔
      ∀ p : I → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i) ≤ 1 → 0 ≤ bill B g C p := by
  constructor
  · rintro ⟨x, hx⟩ p hp hs
    linarith [topup_lower_bound hx p hp hs]
  · intro h
    obtain ⟨m, x, p, hx, hp, hs, eq⟩ := exists_exact_topup B g C hC
    have hm : m = 0 := by linarith [hx.1, h p hp hs]
    exact ⟨x, hm ▸ hx⟩

end MathEconLib.Competition.TransferParticipation
