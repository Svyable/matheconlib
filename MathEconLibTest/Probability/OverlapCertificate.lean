/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.OverlapCertificate
public import MathEconLib.Probability.FinDist.ConditionalExpect
import Mathlib.Tactic.NormNum

/-!
# Controls for the restricted-overlap certificate

* Falsifier: two identical fair-coin events. Independence-based coverage predicts `3/4` and
  additive coverage predicts `1`; the union has probability `1/2`. The row-cap certificate
  (row cap `1`) returns exactly `1/2`.
* Falsifier: the row-cap corollary needs the floor `μ ≥ 0`. With `μ = -1` and an empty event,
  every other hypothesis holds and the bound `1 ≤ 0` fails.
* Sharpness: two disjoint clusters of three identical half-probability events. The row cap is
  `3/2` and the certificate `6 * (1/2)² / (3/2) = 1` equals the covered probability.
-/

@[expose] public section

open MathEconLib.Probability Function

namespace MathEconLibTest.OverlapCertificate

/-- The fair coin. -/
noncomputable abbrev coin : FinDist Bool := FinDist.uniform

/-- Heads. -/
abbrev heads : Set Bool := {b | b = true}

theorem coin_heads : coin.probEvent heads = 1 / 2 := by
  rw [FinDist.probEvent_uniform]
  have h : (Finset.univ.filter fun x : Bool ↦ x ∈ heads) = {true} := by decide
  rw [h]
  norm_num

/-! ## Identical events against independence and additivity -/

/-- Independence-based coverage overstates the union of two identical events. -/
theorem identical_heads_lt_independent :
    coin.probEvent heads < 1 - ∏ _i : Fin 2, (1 - coin.probEvent heads) :=
  coin.probEvent_lt_one_sub_prod_of_identical (m := 2) le_rfl (fun _ ↦ heads) heads
    (fun _ _ ↦ Iff.rfl) heads (fun x ↦ ⟨fun h ↦ ⟨0, h⟩, fun ⟨_, h⟩ ↦ h⟩)
    (by rw [coin_heads]; norm_num) (by rw [coin_heads]; norm_num)

/-- The independence prediction is `3/4`. -/
theorem independent_prediction : 1 - ∏ _i : Fin 2, (1 - coin.probEvent heads) = 3 / 4 := by
  rw [coin_heads]
  norm_num

/-- Additive coverage predicts `1`, double the true union probability. -/
theorem additive_prediction : ∑ _i : Fin 2, coin.probEvent heads = 2 * coin.probEvent heads := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]

/-- The row-cap certificate with floor `1/2` and row cap `1` gives `1/2`, the exact value. -/
theorem identical_heads_certificate :
    ((Finset.univ : Finset (Fin 2)).card : ℝ) * (1 / 2) ^ 2 / 1 ≤ coin.probEvent heads :=
  coin.card_mul_sq_div_le_probEvent_of_row_le Finset.univ (fun _ ↦ heads) heads
    (fun _ _ ↦ subset_rfl) (by norm_num) one_pos (fun _ _ ↦ coin_heads.ge) fun _ _ ↦ by
      rw [show coin.probEvent (heads ∩ heads) = coin.probEvent heads from
        coin.probEvent_congr fun _ ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, h⟩⟩]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, coin_heads]
      norm_num

theorem identical_heads_certificate_exact :
    ((Finset.univ : Finset (Fin 2)).card : ℝ) * (1 / 2) ^ 2 / 1 = coin.probEvent heads := by
  rw [coin_heads, Finset.card_univ, Fintype.card_fin]
  norm_num

/-! ## The floor must be nonnegative -/

/-- Without `0 ≤ μ` the row-cap bound fails: floor `-1`, an empty event, row cap `1`. The
probability floor and the row cap hold, while the claimed bound `1 ≤ 0` fails. -/
theorem row_cap_needs_nonneg_floor :
    (-1 : ℝ) ≤ (FinDist.pure true).probEvent (∅ : Set Bool) ∧
      ∑ _j ∈ (Finset.univ : Finset Unit),
        (FinDist.pure true).probEvent ((∅ : Set Bool) ∩ ∅) ≤ 1 ∧
      (FinDist.pure true).probEvent (∅ : Set Bool) <
        ((Finset.univ : Finset Unit).card : ℝ) * (-1) ^ 2 / 1 := by
  have h0 : (FinDist.pure true).probEvent (∅ : Set Bool) = 0 := by
    simp [FinDist.probEvent_eq_sum_ite]
  have h00 : (FinDist.pure true).probEvent ((∅ : Set Bool) ∩ ∅) = 0 := by
    simp [FinDist.probEvent_eq_sum_ite]
  refine ⟨by rw [h0]; norm_num, ?_, ?_⟩
  · simp only [h00, Finset.sum_const_zero]
    norm_num
  · rw [h0, Finset.card_univ, Fintype.card_unit]
    norm_num

/-! ## Equality on clusters -/

/-- Clusters `{false}` and `{true}`. -/
abbrev cluster (c : Bool) : Set Bool := {b | b = c}

theorem cluster_half (c : Bool) : coin.probEvent (cluster c) = 1 / 2 := by
  rw [FinDist.probEvent_uniform]
  have h : (Finset.univ.filter fun x : Bool ↦ x ∈ cluster c) = {c} := by
    cases c <;> decide
  rw [h]
  norm_num

theorem cluster_disjoint : Pairwise (Disjoint on cluster) := fun a b hab ↦
  Set.disjoint_left.2 fun x ha hb ↦ hab ((show x = a from ha).symm.trans (show x = b from hb))

/-- Two disjoint clusters of three copies each: the certificate equals the union probability. -/
theorem cluster_certificate_exact :
    (Fintype.card (Bool × Fin 3) : ℝ) * (1 / 2) ^ 2 / ((3 : ℕ) * (1 / 2)) =
      coin.probEvent (Set.univ : Set Bool) :=
  coin.card_mul_sq_div_eq_probEvent_of_clusters cluster Set.univ 3 (by norm_num)
    cluster_disjoint (fun x ↦ ⟨fun _ ↦ ⟨x, show x = x from rfl⟩, fun _ ↦ Set.mem_univ x⟩)
    (by norm_num)
    cluster_half

theorem cluster_row_cap (c : Bool) :
    ∑ q : Bool × Fin 3, coin.probEvent (cluster c ∩ cluster q.1) = 3 * (1 / 2) := by
  rw [coin.sum_probEvent_inter_eq_of_clusters cluster 3 cluster_disjoint c, cluster_half]
  norm_num

end MathEconLibTest.OverlapCertificate
