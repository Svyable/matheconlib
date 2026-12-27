/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.GameTheory.ChanceForecastFunding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Robust binary funding under joint - law ambiguity

The grant is fixed before observing the report. The ambiguity set constrains
the joint law of grower and report, not just the conditional forecast.
Below full funding, unrestricted marginal shifts can defeat a deterministic
allocation, while a fair randomized allocation guarantees one half.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace MathEconLib.Examples.ForecastFunding.Chance.GrowerRobust

open Probability GrowerChance

/-- Joint binary law with prior probability p of true and symmetric report error r. -/
def binaryLaw (p r : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) : FinDist (Bool × Bool) :=
  ⟨fun z => (if z.1 then p else 1 - p) * (if z.1 = z.2 then 1 - r else r),
    fun z => mul_nonneg (by split <;> linarith) (by split <;> linarith), by
      rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
      simp; ring⟩

theorem binaryLaw_pmf (p r : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (i s : Bool) :
    (binaryLaw p r hp₀ hp₁ hr₀ hr₁).pmf (i, s) =
      (if i then p else 1 - p) * (if i = s then 1 - r else r) := rfl

def nominal (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1 / 2) : FinDist (Bool × Bool) :=
  binaryLaw (1 / 2) q (by norm_num) (by norm_num) hq₀ (by linarith)

/-- The actual joint law is within a half - L1 radius of the nominal experiment. -/
def Admissible (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1 / 2) (δ : ℝ)
    (J : FinDist (Bool × Bool)) : Prop :=
  (∑ z, |J.pmf z - (nominal q hq₀ hq₁).pmf z|) / 2 ≤ δ

theorem nominal_admissible (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1 / 2)
    (δ : ℝ) (hδ : 0 ≤ δ) : Admissible q hq₀ hq₁ δ (nominal q hq₀ hq₁) := by
  simpa [Admissible] using hδ

private theorem symmetric_admissible (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1 / 2)
    (δ r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (h : |r - q| ≤ δ) :
    Admissible q hq₀ hq₁ δ (binaryLaw (1 / 2) r (by norm_num) (by norm_num) hr₀ hr₁) := by
  unfold Admissible nominal
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp only [binaryLaw_pmf, Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true]
  have h₁ : (1 - 1 / 2 : ℝ) * (1 - r) - (1 - 1 / 2) * (1 - q) = -(1 / 2 * (r - q)) := by ring
  have h₂ : (1 - 1 / 2 : ℝ) * r - (1 - 1 / 2) * q = 1 / 2 * (r - q) := by ring
  have h₃ : (1 / 2 : ℝ) * (1 - r) - 1 / 2 * (1 - q) = -(1 / 2 * (r - q)) := by ring
  have h₄ : (1 / 2 : ℝ) * r - 1 / 2 * q = 1 / 2 * (r - q) := by ring
  rw [h₁, h₂, h₃, h₄]
  simp only [abs_neg, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  linarith

private theorem biased_admissible (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1 / 2)
    (δ p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (h : |p - 1 / 2| ≤ δ) :
    Admissible q hq₀ hq₁ δ (binaryLaw p q hp₀ hp₁ hq₀ (by linarith)) := by
  unfold Admissible nominal
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp only [binaryLaw_pmf, Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true]
  have h₁ : (1 - p) * (1 - q) - (1 - 1 / 2) * (1 - q) = -((p - 1 / 2) * (1 - q)) := by ring
  have h₂ : (1 - p) * q - (1 - 1 / 2) * q = -((p - 1 / 2) * q) := by ring
  have h₃ : p * (1 - q) - 1 / 2 * (1 - q) = (p - 1 / 2) * (1 - q) := by ring
  have h₄ : p * q - 1 / 2 * q = (p - 1 / 2) * q := by ring
  rw [h₁, h₂, h₃, h₄, abs_neg, abs_neg]
  simp only [abs_mul, abs_of_nonneg hq₀, abs_of_nonneg (by linarith : 0 ≤ 1 - q)]
  nlinarith

open Classical in
/-- Success mass under a joint law, without assigning a posterior at null reports. -/
def jointScore (J : FinDist (Bool × Bool)) (s : Bool) (a : Bool → ℝ) : ℝ :=
  ∑ i, J.pmf (i, s) * (if Success i a then 1 else 0)

def deterministic (J : FinDist (Bool × Bool)) (a : Bool → Bool → ℝ) : ℝ :=
  ∑ s, jointScore J s (a s)

def randomized {B : Type*} [Fintype B] (J : FinDist (Bool × Bool))
    (ρ : Bool → FinDist B) (a : Bool → B → Bool → ℝ) : ℝ :=
  ∑ s, ∑ b, (ρ s).pmf b * jointScore J s (a s b)

theorem nominal_score (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1 / 2)
    (s : Bool) (a : Bool → ℝ) :
    jointScore (nominal q hq₀ hq₁) s a =
      score growerPrior (symmetricForecast q hq₀ hq₁) Success s a := by
  classical
  unfold jointScore score nominal
  apply Finset.sum_congr rfl
  intro i _
  rw [binaryLaw_pmf, growerPrior_pmf, symmetricForecast_pmf]
  cases i <;> (simp; ring)

private theorem no_both {g : ℝ} (hg : g < 1) {a : Bool → ℝ} (ha : Feasible g a) :
    ¬ (Success false a ∧ Success true a) := by
  rintro ⟨h₀, h₁⟩
  have h := ha.1
  rw [Fintype.sum_bool] at h
  unfold Success at h₀ h₁
  linarith

private theorem target_success {g : ℝ} (hg : g < 1) (i s : Bool) :
    Success i (targetAllocation g s) ↔ i = s := by
  by_cases h : i = s <;> simp [Success, targetAllocation, h, not_le_of_gt hg]

private theorem target_score {g : ℝ} (hg : g < 1) (J : FinDist (Bool × Bool)) (s t : Bool) :
    jointScore J s (targetAllocation g t) = J.pmf (t, s) := by
  classical
  unfold jointScore
  simp_rw [target_success hg]
  cases t <;> simp

private theorem exists_dominating_target {g : ℝ} (hg : g < 1)
    (a : Bool → Bool → ℝ) (ha : ∀ s, Feasible g (a s)) :
    ∃ f : Bool → Bool, ∀ J s, jointScore J s (a s) ≤ jointScore J s (targetAllocation g (f s)) := by
  classical
  let f : Bool → Bool := fun s => if Success true (a s) then true else false
  refine ⟨f, ?_⟩
  intro J s
  unfold jointScore
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (J.nonneg (i, s))
  by_cases hi : Success i (a s)
  · have he : i = f s := by
      cases i
      · have hn : ¬ Success true (a s) := fun ht => no_both hg (ha s) ⟨hi, ht⟩
        simp [f, hn]
      · simp [f, hi]
    rw [ite_eq_left hi, target_success hg, ite_eq_left he]
  · simp [hi]
    split <;> norm_num

private theorem diagonal_lower (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1 / 2)
    (δ : ℝ) (J : FinDist (Bool × Bool)) (hJ : Admissible q hq₀ hq₁ δ J) :
    max 0 (1 - q - δ) ≤ J.pmf (false, false) + J.pmf (true, true) := by
  have hs := J.sum_one
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool] at hs
  unfold Admissible nominal at hJ
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool] at hJ
  simp only [binaryLaw_pmf, Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true] at hJ
  apply max_le
  · exact add_nonneg (J.nonneg _) (J.nonneg _)
  · linarith [neg_abs_le (J.pmf (false, false) - (1 - 1 / 2) * (1 - q)),
      le_abs_self (J.pmf (false, true) - (1 - 1 / 2) * q),
      le_abs_self (J.pmf (true, false) - 1 / 2 * q),
      neg_abs_le (J.pmf (true, true) - 1 / 2 * (1 - q))]

private theorem target_deterministic_eq {g : ℝ} (hg : g < 1)
    (J : FinDist (Bool × Bool)) (f : Bool → Bool) :
    deterministic J (fun s => targetAllocation g (f s)) =
      J.pmf (f false, false) + J.pmf (f true, true) := by
  simp [deterministic, target_score hg, add_comm]

/-- Following the report attains the robust deterministic lower guarantee. -/
theorem follow_robust (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1 / 2)
    (δ g : ℝ) (hg : g < 1) (J : FinDist (Bool × Bool))
    (hJ : Admissible q hq₀ hq₁ δ J) :
    max 0 (1 - q - δ) ≤ deterministic J (targetAllocation g) := by
  rw [show targetAllocation g = fun s => targetAllocation g (id s) from rfl,
    target_deterministic_eq hg]
  exact diagonal_lower q hq₀ hq₁ δ J hJ

/-- Every deterministic choice has an adversarial law with success at most
the report - following guarantee. The adversary may change the state marginal. -/
theorem deterministic_robust_upper (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1 / 2)
    (δ : ℝ) (hδ : 0 ≤ δ) (g : ℝ) (hg : g < 1)
    (a : Bool → Bool → ℝ) (ha : ∀ s, Feasible g (a s)) :
    ∃ J, Admissible q hq₀ hq₁ δ J ∧ deterministic J a ≤ max 0 (1 - q - δ) := by
  obtain ⟨f, hf⟩ := exists_dominating_target hg a ha
  suffices ∃ J, Admissible q hq₀ hq₁ δ J ∧
      deterministic J (fun s => targetAllocation g (f s)) ≤ max 0 (1 - q - δ) by
    obtain ⟨J, hJ, h⟩ := this
    exact ⟨J, hJ, (Finset.sum_le_sum fun s _ => hf J s).trans h⟩
  cases hf₀ : f false <;> cases hf₁ : f true
  · let p := min 1 (1 / 2 + δ)
    have hp₀ : 0 ≤ p := le_min (by norm_num) (by linarith)
    have hp₁ : p ≤ 1 := min_le_left _ _
    have hp : |p - 1 / 2| ≤ δ := by
      rw [abs_le]
      dsimp [p]
      constructor
      · exact le_sub_iff_add_le.mpr (le_min (by linarith) (by linarith))
      · linarith [min_le_right (1 : ℝ) (1 / 2 + δ)]
    refine ⟨binaryLaw p q hp₀ hp₁ hq₀ (by linarith), biased_admissible q hq₀ hq₁ δ p hp₀ hp₁ hp, ?_⟩
    rw [target_deterministic_eq hg, hf₀, hf₁, binaryLaw_pmf, binaryLaw_pmf]
    simp only [Bool.false_eq_true, ite_false, ite_true]
    dsimp [p]
    rcases le_total (1 : ℝ) (1 / 2 + δ) with h|h
    · rw [min_eq_left h]
      ring_nf
      exact le_max_left _ _
    · rw [min_eq_right h]
      apply le_trans _ (le_max_right 0 (1 - q - δ))
      ring_nf
      linarith
  · let r := min 1 (q + δ)
    have hr₀ : 0 ≤ r := le_min (by norm_num) (by linarith)
    have hr₁ : r ≤ 1 := min_le_left _ _
    have hr : |r - q| ≤ δ := by
      rw [abs_le]
      dsimp [r]
      constructor
      · exact le_sub_iff_add_le.mpr (le_min (by linarith) (by linarith))
      · linarith [min_le_right (1 : ℝ) (q + δ)]
    refine ⟨binaryLaw (1 / 2) r (by norm_num) (by norm_num) hr₀ hr₁,
      symmetric_admissible q hq₀ hq₁ δ r hr₀ hr₁ hr, ?_⟩
    rw [target_deterministic_eq hg, hf₀, hf₁, binaryLaw_pmf, binaryLaw_pmf]
    simp only [ite_true]
    dsimp [r]
    rcases le_total (1 : ℝ) (q + δ) with h|h
    · rw [min_eq_left h]; norm_num
    · rw [min_eq_right h]; linarith [le_max_right 0 (1 - q - δ)]
  · let r := max 0 (q - δ)
    have hr₀ : 0 ≤ r := le_max_left _ _
    have hr₁ : r ≤ 1 := max_le (by norm_num) (by linarith)
    have hr : |r - q| ≤ δ := by
      rw [abs_le]
      dsimp [r]
      constructor
      · linarith [le_max_right 0 (q - δ)]
      · exact sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith))
    refine ⟨binaryLaw (1 / 2) r (by norm_num) (by norm_num) hr₀ hr₁,
      symmetric_admissible q hq₀ hq₁ δ r hr₀ hr₁ hr, ?_⟩
    rw [target_deterministic_eq hg, hf₀, hf₁, binaryLaw_pmf, binaryLaw_pmf]
    simp only [Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true]
    dsimp [r]
    rcases le_total (0 : ℝ) (q - δ) with h|h
    · rw [max_eq_right h]; linarith [le_max_right 0 (1 - q - δ)]
    · rw [max_eq_left h]; norm_num
  · let p := max 0 (1 / 2 - δ)
    have hp₀ : 0 ≤ p := le_max_left _ _
    have hp₁ : p ≤ 1 := max_le (by norm_num) (by linarith)
    have hp : |p - 1 / 2| ≤ δ := by
      rw [abs_le]
      dsimp [p]
      constructor
      · linarith [le_max_right 0 (1 / 2 - δ)]
      · exact sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith))
    refine ⟨binaryLaw p q hp₀ hp₁ hq₀ (by linarith), biased_admissible q hq₀ hq₁ δ p hp₀ hp₁ hp, ?_⟩
    rw [target_deterministic_eq hg, hf₀, hf₁, binaryLaw_pmf, binaryLaw_pmf]
    simp only [Bool.true_eq_false, ite_false, ite_true]
    dsimp [p]
    rcases le_total (0 : ℝ) (1 / 2 - δ) with h|h
    · rw [max_eq_right h]
      apply le_trans _ (le_max_right 0 (1 - q - δ))
      ring_nf
      linarith
    · rw [max_eq_left h]; norm_num

/-- Independent fair funding of one grower guarantees one half on every joint law. -/
theorem fair_randomized (J : FinDist (Bool × Bool)) (g : ℝ) (hg : g < 1) :
    randomized J (fun _ => growerPrior) (fun _ b => targetAllocation g b) = 1 / 2 := by
  unfold randomized
  simp_rw [growerPrior_pmf, target_score hg]
  rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  have hs := J.sum_one
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool] at hs
  linarith

/-- The direct joint score agrees with the actual #294 nominal continuous
allocation model, including finite randomized allocations. -/
theorem nominal_randomized {B : Type*} [Fintype B] (q : ℝ)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1 / 2) (ρ : Bool → FinDist B)
    (a : Bool → B → Bool → ℝ) :
    randomized (nominal q hq₀ hq₁) ρ a =
      randomizedSuccess growerPrior (symmetricForecast q hq₀ hq₁) Success ρ a := by
  unfold randomized randomizedSuccess
  simp_rw [nominal_score]

/-- A symmetric forecast can remove all advantages of randomized policies
beyond the larger of fair funding and the surviving report advantage. -/
theorem randomized_robust_upper {B : Type*} [Fintype B] (q : ℝ)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1 / 2) (δ : ℝ) (hδ : 0 ≤ δ)
    (g : ℝ) (hg : g < 1) (ρ : Bool → FinDist B)
    (a : Bool → B → Bool → ℝ) (ha : ∀ s b, Feasible g (a s b)) :
    ∃ J, Admissible q hq₀ hq₁ δ J ∧ randomized J ρ a ≤ max (1 / 2) (1 - q - δ) := by
  let r := min (1 / 2) (q + δ)
  have hr₀ : 0 ≤ r := le_min (by norm_num) (by linarith)
  have hr₁ : r ≤ 1 / 2 := min_le_left _ _
  have hr : |r - q| ≤ δ := by
    rw [abs_le]
    dsimp [r]
    constructor
    · exact le_sub_iff_add_le.mpr (le_min (by linarith) (by linarith))
    · linarith [min_le_right (1 / 2 : ℝ) (q + δ)]
  refine ⟨nominal r hr₀ hr₁, symmetric_admissible q hq₀ hq₁ δ r hr₀ (by linarith) hr, ?_⟩
  rw [nominal_randomized]
  have h := randomized_le_best r hr₀ hr₁ g hg.le ρ a ha
  rw [best, ite_eq_right (ne_of_lt hg)] at h
  apply h.trans
  dsimp [r]
  rcases le_total (1 / 2 : ℝ) (q + δ) with hh|hh
  · rw [min_eq_left hh]; linarith [le_max_left (1 / 2 : ℝ) (1 - q - δ)]
  · rw [min_eq_right hh]; linarith [le_max_right (1 / 2 : ℝ) (1 - q - δ)]

/-- An attaining feasible lottery is either deterministic report - following or a fair coin. -/
theorem randomized_robust_attained (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1 / 2)
    (δ g : ℝ) (hg₀ : 0 ≤ g) (hg : g < 1) :
    ∃ (ρ : Bool → FinDist Bool) (a : Bool → Bool → Bool → ℝ),
      (∀ s b, Feasible g (a s b)) ∧
      ∀ J, Admissible q hq₀ hq₁ δ J → max (1 / 2) (1 - q - δ) ≤ randomized J ρ a := by
  classical
  by_cases h : 1 / 2 ≤ 1 - q - δ
  · refine ⟨fun _ => growerPrior, fun s _ => targetAllocation g s,
      fun s _ => target_feasible g hg₀ hg.le s, ?_⟩
    intro J hJ
    have he : randomized J (fun _ => growerPrior) (fun s _ => targetAllocation g s) =
        deterministic J (targetAllocation g) := by
      unfold randomized deterministic
      simp_rw [← Finset.sum_mul, FinDist.sum_one, one_mul]
    rw [he, max_eq_right h]
    exact (le_max_right 0 _).trans (follow_robust q hq₀ hq₁ δ g hg J hJ)
  · refine ⟨fun _ => growerPrior, fun _ b => targetAllocation g b,
      fun _ b => target_feasible g hg₀ hg.le b, ?_⟩
    intro J _
    rw [fair_randomized J g hg, max_eq_left (le_of_not_ge h)]

/-- At full funding, every report can cover both growers. -/
theorem full_funding (J : FinDist (Bool × Bool)) :
    deterministic J (targetAllocation 1) = 1 := by
  classical
  unfold deterministic jointScore
  simp only [Success, targetAllocation, ite_self, le_refl, ite_true, mul_one]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type, J.sum_one]

/-- Holding the prior fixed prevents the adversary from defeating the constant policy. -/
theorem fixed_prior_constant (J : FinDist (Bool × Bool)) (g : ℝ) (hg : g < 1)
    (hprior : J.pmf (true, false) + J.pmf (true, true) = 1 / 2) :
    deterministic J (fun _ => targetAllocation g true) = 1 / 2 := by
  rw [target_deterministic_eq hg]
  exact hprior

end MathEconLib.Examples.ForecastFunding.Chance.GrowerRobust
