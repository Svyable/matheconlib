/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.GameTheory.ForecastFunding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Funding success probabilities under a public grant

A prior and a forecast induce joint state/report masses. For a common finite
menu of feasible allocations, maximize the joint success mass separately for
each report. This gives an attained deterministic optimum; finite
randomization does not help. Garbling cannot increase the optimum.
Unlike a statewise guarantee, the chance constraint prices the probability
of failure. The exact agreement with the guaranteed bridge requires a
full-support prior and a baseline-feasible menu even for empty reports.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace MathEconLib.Examples.ForecastFunding.Chance

open Probability Finset

variable {Ω S T A B : Type*} [Fintype Ω] [Fintype S]

open Classical in
/-- Joint success mass attributable to one report and its proposed allocation. -/
def score (prior : FinDist Ω) (P : Ω → FinDist S) (success : Ω → A → Prop)
    (s : S) (a : A) : ℝ :=
  ∑ ω, prior.pmf ω * (P ω).pmf s * (if success ω a then 1 else 0)

/-- Total probability of the report, without conditioning on it. -/
def reportMass (prior : FinDist Ω) (P : Ω → FinDist S) (s : S) : ℝ :=
  ∑ ω, prior.pmf ω * (P ω).pmf s

theorem sum_reportMass (prior : FinDist Ω) (P : Ω → FinDist S) :
    ∑ s, reportMass prior P s = 1 := by
  unfold reportMass
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, FinDist.sum_one, mul_one]
  exact prior.sum_one

theorem score_le_reportMass (prior : FinDist Ω) (P : Ω → FinDist S)
    (success : Ω → A → Prop) (s : S) (a : A) :
    score prior P success s a ≤ reportMass prior P s := by
  classical
  apply Finset.sum_le_sum
  intro ω _
  by_cases h : success ω a
  · simp [h]
  · simp only [h, ite_false, mul_zero]
    exact mul_nonneg (prior.nonneg ω) ((P ω).nonneg s)

/-- The optimal success curve at a grant with a nonempty common menu. -/
def optimalSuccess (prior : FinDist Ω) (P : Ω → FinDist S) (success : Ω → A → Prop)
    (M : Finset A) (hM : M.Nonempty) : ℝ :=
  ∑ s, M.sup' hM (score prior P success s)

/-- A report-dependent deterministic decision. -/
def deterministicSuccess (prior : FinDist Ω) (P : Ω → FinDist S) (success : Ω → A → Prop)
    (a : S → A) : ℝ :=
  ∑ s, score prior P success s (a s)

/-- A finite randomization of report-dependent allocations on an arbitrary
finite index type, without randomizing the grant itself. -/
def randomizedSuccess [Fintype B] (prior : FinDist Ω) (P : Ω → FinDist S)
    (success : Ω → A → Prop) (ρ : S → FinDist B) (a : S → B → A) : ℝ :=
  ∑ s, ∑ b, (ρ s).pmf b * score prior P success s (a s b)

/-- Every feasible deterministic decision is bounded by the reportwise maximum. -/
theorem deterministic_le_optimal (prior : FinDist Ω) (P : Ω → FinDist S)
    (success : Ω → A → Prop) {M : Finset A} (hM : M.Nonempty)
    (a : S → A) (ha : ∀ s, a s ∈ M) :
    deterministicSuccess prior P success a ≤ optimalSuccess prior P success M hM := by
  exact Finset.sum_le_sum fun s _ => Finset.le_sup' _ (ha s)

/-- The optimum is attained, including ties and zero-mass reports. -/
theorem exists_deterministic_optimal (prior : FinDist Ω) (P : Ω → FinDist S)
    (success : Ω → A → Prop) {M : Finset A} (hM : M.Nonempty) :
    ∃ a : S → M, deterministicSuccess prior P success (fun s => (a s).val) =
      optimalSuccess prior P success M hM := by
  have hx (s : S) : ∃ a : M, M.sup' hM (score prior P success s) =
      score prior P success s a.val := by
    obtain ⟨a, ha, he⟩ := Finset.exists_mem_eq_sup' hM (score prior P success s)
    exact ⟨⟨a, ha⟩, he⟩
  choose a ha using hx
  exact ⟨a, Finset.sum_congr rfl fun s _ => (ha s).symm⟩

/-- No finite lottery of feasible allocations can improve the attained
deterministic success probability. -/
theorem randomized_le_optimal [Fintype B] (prior : FinDist Ω) (P : Ω → FinDist S)
    (success : Ω → A → Prop) {M : Finset A} (hM : M.Nonempty)
    (ρ : S → FinDist B) (a : S → B → A) (ha : ∀ s b, a s b ∈ M) :
    randomizedSuccess prior P success ρ a ≤ optimalSuccess prior P success M hM := by
  apply Finset.sum_le_sum
  intro s _
  calc
    _ ≤ ∑ b, (ρ s).pmf b * M.sup' hM (score prior P success s) := by
      exact Finset.sum_le_sum fun b _ =>
        mul_le_mul_of_nonneg_left (Finset.le_sup' _ (ha s b)) ((ρ s).nonneg b)
    _ = _ := by rw [← Finset.sum_mul, (ρ s).sum_one, one_mul]

/-- Embedding a deterministic optimizer into the finite lottery class by
point masses proves attainment there as well. -/
theorem exists_randomized_optimal (prior : FinDist Ω) (P : Ω → FinDist S)
    (success : Ω → A → Prop) {M : Finset A} (hM : M.Nonempty) :
    ∃ ρ : S → FinDist M, randomizedSuccess prior P success ρ
      (fun _ b => b.val) = optimalSuccess prior P success M hM := by
  classical
  obtain ⟨a, ha⟩ := exists_deterministic_optimal prior P success hM
  refine ⟨fun s => FinDist.pure (a s), ?_⟩
  rw [← ha]
  unfold randomizedSuccess deterministicSuccess
  apply Finset.sum_congr rfl
  intro s _
  simp [ite_mul]

/-- Success never exceeds probability one. -/
theorem optimal_le_one (prior : FinDist Ω) (P : Ω → FinDist S)
    (success : Ω → A → Prop) {M : Finset A} (hM : M.Nonempty) :
    optimalSuccess prior P success M hM ≤ 1 := by
  rw [← sum_reportMass prior P]
  exact Finset.sum_le_sum fun s _ =>
    Finset.sup'_le _ _ fun a _ => score_le_reportMass prior P success s a

/-- Nested feasible allocation menus make the success curve weakly increasing. -/
theorem optimal_mono_menu (prior : FinDist Ω) (P : Ω → FinDist S)
    (success : Ω → A → Prop) {M N : Finset A} (hM : M.Nonempty) (hN : N.Nonempty)
    (h : M ⊆ N) :
    optimalSuccess prior P success M hM ≤ optimalSuccess prior P success N hN := by
  exact Finset.sum_le_sum fun s _ =>
    Finset.sup'_le _ _ fun a ha => Finset.le_sup' _ (h ha)

variable [Fintype T]

/-- A garbled report's success mass is a nonnegative weighted sum of the
original report scores. -/
theorem score_garbling (prior : FinDist Ω) (P : Ω → FinDist S) (K : S → FinDist T)
    (success : Ω → A → Prop) (t : T) (a : A) :
    score prior (fun ω => FinDist.finMixture (P ω) K) success t a =
      ∑ s, (K s).pmf t * score prior P success s a := by
  unfold score
  simp only [FinDist.finMixture_pmf, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro ω _
  ring

/-- Blackwell monotonicity for the fixed-grant success criterion.
The feasible menu is common to all reports of both experiments. -/
theorem optimal_garbling_le (prior : FinDist Ω) (P : Ω → FinDist S) (K : S → FinDist T)
    (success : Ω → A → Prop) {M : Finset A} (hM : M.Nonempty) :
    optimalSuccess prior (fun ω => FinDist.finMixture (P ω) K) success M hM ≤
      optimalSuccess prior P success M hM := by
  have h (t : T) : M.sup' hM
      (score prior (fun ω => FinDist.finMixture (P ω) K) success t) ≤
      ∑ s, (K s).pmf t * M.sup' hM (score prior P success s) := by
    apply Finset.sup'_le
    intro a ha
    rw [score_garbling]
    exact Finset.sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_left (Finset.le_sup' _ ha) ((K s).nonneg t)
  unfold optimalSuccess
  calc
    _ ≤ ∑ t : T, ∑ s : S, (K s).pmf t * M.sup' hM (score prior P success s) :=
      Finset.sum_le_sum fun t _ => h t
    _ = _ := by rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, FinDist.sum_one, one_mul]

omit [Fintype T] in
/-- Chance feasibility is equivalent to the single threshold test; an
attaining deterministic decision can always replace a finite lottery. -/
theorem chance_iff (prior : FinDist Ω) (P : Ω → FinDist S) (success : Ω → A → Prop)
    {M : Finset A} (hM : M.Nonempty) (ε : ℝ) :
    (∃ ρ : S → FinDist M, 1 - ε ≤ randomizedSuccess prior P success ρ (fun _ b => b.val)) ↔
      1 - ε ≤ optimalSuccess prior P success M hM := by
  constructor
  · rintro ⟨ρ, h⟩
    exact h.trans (randomized_le_optimal prior P success hM ρ _ fun _ b => b.property)
  · intro h
    obtain ⟨ρ, hρ⟩ := exists_randomized_optimal prior P success hM
    exact ⟨ρ, hρ.symm ▸ h⟩

omit [Fintype T] in
/-- Full prior support makes zero failure exactly equivalent to covering
every state consistent with that report. -/
theorem score_eq_mass_iff (prior : FinDist Ω) (P : Ω → FinDist S)
    (success : Ω → A → Prop) (hfull : ∀ ω, 0 < prior.pmf ω) (s : S) (a : A) :
    score prior P success s a = reportMass prior P s ↔
      ∀ ω ∈ cell P s, success ω a := by
  classical
  constructor
  · intro he ω hω
    have hz : (∑ i, (prior.pmf i * (P i).pmf s -
        prior.pmf i * (P i).pmf s * (if success i a then 1 else 0))) = 0 := by
      rw [Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr he.symm
    have hn (i : Ω) : 0 ≤ prior.pmf i * (P i).pmf s -
        prior.pmf i * (P i).pmf s * (if success i a then 1 else 0) := by
      by_cases hi : success i a
      · simp [hi]
      · simp only [hi, ite_false, mul_zero, sub_zero]
        exact mul_nonneg (prior.nonneg i) ((P i).nonneg s)
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp hz ω (mem_univ _)
    by_contra hfail
    simp only [hfail, ite_false, mul_zero, sub_zero] at hzero
    exact (mul_pos (hfull ω) (show 0 < (P ω).pmf s from hω)).ne' hzero
  · intro h
    apply Finset.sum_congr rfl
    intro ω _
    by_cases hp : 0 < (P ω).pmf s
    · simp [h ω hp]
    · have hz : (P ω).pmf s = 0 := le_antisymm (le_of_not_gt hp) ((P ω).nonneg s)
      rw [hz, mul_zero, zero_mul]

omit [Fintype T] in
/-- At zero risk, reportwise covering with baseline feasible allocations
recovers the original guaranteed-grant criterion. The representation
hypothesis describes the same allocation problem, including empty cells. -/
theorem optimal_eq_one_iff_guarantees (prior : FinDist Ω) (P : Ω → FinDist S)
    (success : Ω → A → Prop) (hfull : ∀ ω, 0 < prior.pmf ω)
    {M : Finset A} (hM : M.Nonempty) (D : Set Ω → ℝ → Prop) (g : ℝ)
    (hrep : ∀ C, D C g ↔ ∃ a ∈ M, ∀ ω ∈ C, success ω a) :
    optimalSuccess prior P success M hM = 1 ↔ Guarantees D P g := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := exists_deterministic_optimal prior P success hM
    have hz : ∑ s, (reportMass prior P s - score prior P success s (a s).val) = 0 := by
      rw [Finset.sum_sub_distrib, sum_reportMass]
      change 1 - deterministicSuccess prior P success (fun s => (a s).val) = 0
      rw [ha, h, sub_self]
    intro s
    have he := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ =>
      sub_nonneg.mpr (score_le_reportMass prior P success t (a t).val))).mp hz s (mem_univ s)
    exact (hrep _).mpr ⟨(a s).val, (a s).property,
      (score_eq_mass_iff prior P success hfull s _).mp (sub_eq_zero.mp he).symm⟩
  · intro h
    have hx (s : S) : ∃ a : M, score prior P success s a.val = reportMass prior P s := by
      obtain ⟨a, ha, hs⟩ := (hrep _).mp (h s)
      exact ⟨⟨a, ha⟩, (score_eq_mass_iff prior P success hfull s _).mpr hs⟩
    choose a ha using hx
    have he : deterministicSuccess prior P success (fun s => (a s).val) = 1 := by
      unfold deterministicSuccess
      calc
        _ = ∑ s, reportMass prior P s := Finset.sum_congr rfl fun s _ => ha s
        _ = _ := sum_reportMass prior P
    exact le_antisymm (optimal_le_one prior P success hM)
      (he ▸ deterministic_le_optimal prior P success hM _ fun s => (a s).property)

omit [Fintype T] in
/-- Any nonempty finite feasible-grant set has an attained least grant.
The chance test and the menu are evaluated at the same fixed grant. -/
theorem exists_least_finite_grant (prior : FinDist Ω) (P : Ω → FinDist S)
    (success : Ω → A → Prop) (G : Finset ℝ) (M : ℝ → Finset A)
    (hM : ∀ g, (M g).Nonempty) (ε : ℝ)
    (hfeas : ∃ g ∈ G, 1 - ε ≤ optimalSuccess prior P success (M g) (hM g)) :
    ∃ g, IsLeast {g | g ∈ G ∧ 1 - ε ≤ optimalSuccess prior P success (M g) (hM g)} g := by
  classical
  let H := G.filter fun g => 1 - ε ≤ optimalSuccess prior P success (M g) (hM g)
  have hH : H.Nonempty := by
    obtain ⟨g, hg, hf⟩ := hfeas
    exact ⟨g, mem_filter.mpr ⟨hg, hf⟩⟩
  refine ⟨H.min' hH, mem_filter.mp (H.min'_mem hH), ?_⟩
  intro g hg
  exact H.min'_le _ (mem_filter.mpr hg)

namespace GrowerChance

/-- Feasible continuous two-grower allocations at a common grant. -/
def Feasible (g : ℝ) (a : Bool → ℝ) : Prop :=
  (∑ i, a i) = 1 + g ∧ 0 ≤ g ∧ ∀ i, 0 ≤ a i ∧ a i ≤ 1

def Success (ω : Bool) (a : Bool → ℝ) : Prop := 1 ≤ a ω

/-- The underlying success model is the same allocation problem as
the guaranteed two-grower example, not a different payoff. -/
theorem covers_iff (C : Set Bool) (g : ℝ) :
    Growers.covers C g ↔ ∃ a, Feasible g a ∧ ∀ ω ∈ C, Success ω a := by
  simp only [Growers.covers, Feasible, Success, and_assoc]

def growerPrior : FinDist Bool :=
  ⟨fun _ => 1 / 2, fun _ => by norm_num, by rw [Fintype.sum_bool]; norm_num⟩

theorem growerPrior_pmf (i : Bool) : growerPrior.pmf i = 1 / 2 := rfl

/-- The symmetric binary forecast with error probability q. -/
def symmetricForecast (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1 / 2) (i : Bool) :
    FinDist Bool :=
  ⟨fun s => if i = s then 1 - q else q,
    fun s => by change 0 ≤ if i = s then 1 - q else q; split <;> linarith,
    by cases i <;> simp⟩

theorem symmetricForecast_pmf (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1 / 2) (i s : Bool) :
    (symmetricForecast q hq₀ hq₁ i).pmf s = if i = s then 1 - q else q := rfl

open Classical in
/-- Conditional success expressed as joint mass; no posterior is assigned
to a zero-mass cell. -/
theorem binary_score (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1 / 2)
    (s : Bool) (a : Bool → ℝ) :
    score growerPrior (symmetricForecast q hq₀ hq₁) Success s a =
      (1 - q) / 2 * (if Success s a then 1 else 0) +
        q / 2 * (if Success (!s) a then 1 else 0) := by
  classical
  cases s <;> simp only [score, Fintype.sum_bool, growerPrior_pmf, symmetricForecast_pmf,
    Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false, Bool.not_false, Bool.not_true,
    eq_self] <;> ring

/-- Neither continuous allocation freedom nor fractional payments can
cover both growers at a grant below one. -/
theorem score_le_fixed_grant (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1 / 2)
    (g : ℝ) (hg₁ : g ≤ 1) (s : Bool) (a : Bool → ℝ) (ha : Feasible g a) :
    score growerPrior (symmetricForecast q hq₀ hq₁) Success s a ≤
      if g = 1 then 1 / 2 else (1 - q) / 2 := by
  classical
  rw [binary_score]
  by_cases hg : g = 1
  · simp only [hg, ite_true]
    split_ifs <;> linarith
  · have hlt : g < 1 := lt_of_le_of_ne hg₁ hg
    have hboth : ¬ (Success s a ∧ Success (!s) a) := by
      rintro ⟨hs, ht⟩
      have hb := ha.1
      rw [Fintype.sum_bool] at hb
      cases s <;> simp [Success] at hs ht <;> linarith
    simp only [hg, ite_false]
    by_cases hs : Success s a <;> by_cases ht : Success (!s) a
    · exact False.elim (hboth ⟨hs, ht⟩)
    · simp [hs, ht]
    · simp [hs, ht]; linarith
    · simp [hs, ht]; linarith

/-- Fund the reported grower first; give the residual grant to the other. -/
def targetAllocation (g : ℝ) (s i : Bool) : ℝ := if i = s then 1 else g

theorem target_feasible (g : ℝ) (hg₀ : 0 ≤ g) (hg₁ : g ≤ 1) (s : Bool) :
    Feasible g (targetAllocation g s) := by
  refine ⟨?_, hg₀, ?_⟩
  · cases s <;> simp [targetAllocation, add_comm]
  · intro i
    by_cases hi : i = s <;> simp [targetAllocation, hi, hg₀, hg₁]

theorem target_score_eq (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1 / 2)
    (g : ℝ) (hg₁ : g ≤ 1) (s : Bool) :
    score growerPrior (symmetricForecast q hq₀ hq₁) Success s (targetAllocation g s) =
      if g = 1 then 1 / 2 else (1 - q) / 2 := by
  classical
  rw [binary_score]
  have hs : Success s (targetAllocation g s) := by simp [Success, targetAllocation]
  have ht : Success (!s) (targetAllocation g s) ↔ 1 ≤ g := by
    cases s <;> simp [Success, targetAllocation]
  rw [ite_eq_left hs]
  by_cases hg : g = 1
  · have ht' : Success (!s) (targetAllocation g s) := ht.mpr (by rw [hg])
    rw [ite_eq_left ht', ite_eq_left hg]
    ring
  · have hnot : ¬ 1 ≤ g := not_le_of_gt (lt_of_le_of_ne hg₁ hg)
    rw [ite_eq_right (fun h => hnot (ht.mp h)), ite_eq_right hg]
    ring

/-- The exact optimal success curve on the normalized grant interval. -/
def best (q g : ℝ) : ℝ := if g = 1 then 1 else 1 - q

theorem deterministic_le_best (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1 / 2)
    (g : ℝ) (hg₁ : g ≤ 1) (a : Bool → Bool → ℝ) (ha : ∀ s, Feasible g (a s)) :
    deterministicSuccess growerPrior (symmetricForecast q hq₀ hq₁) Success a ≤ best q g := by
  calc
    _ ≤ ∑ _s : Bool, (if g = 1 then 1 / 2 else (1 - q) / 2) :=
      Finset.sum_le_sum fun s _ => score_le_fixed_grant q hq₀ hq₁ g hg₁ s (a s) (ha s)
    _ = _ := by rw [Fintype.sum_bool]; unfold best; split_ifs <;> ring

theorem target_best (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1 / 2)
    (g : ℝ) (hg₁ : g ≤ 1) :
    deterministicSuccess growerPrior (symmetricForecast q hq₀ hq₁) Success
      (targetAllocation g) = best q g := by
  unfold deterministicSuccess
  simp_rw [target_score_eq q hq₀ hq₁ g hg₁]
  rw [Fintype.sum_bool]
  unfold best
  split_ifs <;> ring

/-- Finite lotteries of continuous feasible allocations cannot improve
this sharp fixed-grant success curve. -/
theorem randomized_le_best {B : Type*} [Fintype B]
    (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1 / 2) (g : ℝ) (hg₁ : g ≤ 1)
    (ρ : Bool → FinDist B) (a : Bool → B → Bool → ℝ)
    (ha : ∀ s b, Feasible g (a s b)) :
    randomizedSuccess growerPrior (symmetricForecast q hq₀ hq₁) Success ρ a ≤ best q g := by
  have h (s : Bool) :
      ∑ b, (ρ s).pmf b * score growerPrior (symmetricForecast q hq₀ hq₁) Success s (a s b) ≤
        if g = 1 then 1 / 2 else (1 - q) / 2 := by
    calc
      _ ≤ ∑ b, (ρ s).pmf b * (if g = 1 then 1 / 2 else (1 - q) / 2) :=
        Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
          (score_le_fixed_grant q hq₀ hq₁ g hg₁ s (a s b) (ha s b)) ((ρ s).nonneg b)
      _ = _ := by rw [← Finset.sum_mul, (ρ s).sum_one, one_mul]
  calc
    _ ≤ ∑ _s : Bool, (if g = 1 then 1 / 2 else (1 - q) / 2) :=
      Finset.sum_le_sum fun s _ => h s
    _ = _ := by rw [Fintype.sum_bool]; unfold best; split_ifs <;> ring

def ChanceFeasible (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1 / 2) (g ε : ℝ) : Prop :=
  ∃ a : Bool → Bool → ℝ, (∀ s, Feasible g (a s)) ∧
    1 - ε ≤ deterministicSuccess growerPrior (symmetricForecast q hq₀ hq₁) Success a

theorem grower_chance_iff (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1 / 2) (g ε : ℝ)
    (hg₀ : 0 ≤ g) (hg₁ : g ≤ 1) :
    ChanceFeasible q hq₀ hq₁ g ε ↔ 1 - ε ≤ best q g := by
  constructor
  · rintro ⟨a, ha, h⟩
    exact h.trans (deterministic_le_best q hq₀ hq₁ g hg₁ a ha)
  · intro h
    refine ⟨targetAllocation g, target_feasible g hg₀ hg₁, ?_⟩
    rwa [target_best q hq₀ hq₁ g hg₁]

/-- The exact minimum grant is zero if the report error fits the accepted
risk, and one otherwise. This is an attained threshold, not a limit. -/
theorem minimum_grant (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1 / 2) (ε : ℝ) (hε : 0 ≤ ε) :
    IsLeast {g : ℝ | 0 ≤ g ∧ g ≤ 1 ∧ ChanceFeasible q hq₀ hq₁ g ε}
      (if q ≤ ε then 0 else 1) := by
  by_cases hqε : q ≤ ε
  · simp only [hqε, ite_true]
    refine ⟨⟨le_rfl, zero_le_one, ?_⟩, fun g hg => hg.1⟩
    apply (grower_chance_iff q hq₀ hq₁ 0 ε le_rfl zero_le_one).mpr
    simp [best]; linarith
  · simp only [hqε, ite_false]
    refine ⟨⟨zero_le_one, le_rfl, ?_⟩, ?_⟩
    · apply (grower_chance_iff q hq₀ hq₁ 1 ε zero_le_one le_rfl).mpr
      simp [best]; linarith
    · intro g hg
      have hs := (grower_chance_iff q hq₀ hq₁ g ε hg.1 hg.2.1).mp hg.2.2
      by_contra! hlt
      have hne : g ≠ 1 := ne_of_lt hlt
      simp [best, hne] at hs
      exact hqε (by linarith)

/-- In the actual continuous model, zero tolerated failure recovers the
original guarantee, at every grant in the feasible normalized interval. -/
theorem zero_risk_iff_guarantees (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1 / 2)
    (g : ℝ) (hg₀ : 0 ≤ g) (hg₁ : g ≤ 1) :
    ChanceFeasible q hq₀ hq₁ g 0 ↔ Guarantees Growers.covers
      (symmetricForecast q hq₀ hq₁) g := by
  rw [grower_chance_iff q hq₀ hq₁ g 0 hg₀ hg₁]
  by_cases hq : q = 0
  · have hp : symmetricForecast q hq₀ hq₁ = fun i => FinDist.pure i := by
      funext i
      apply FinDist.ext
      intro s
      rw [symmetricForecast_pmf, FinDist.pure_pmf, hq]
      split <;> norm_num
    rw [hp, Growers.precise.interval]
    simp [worst, hg₀, hg₁, best, hq]
  · have hfull (i s : Bool) : 0 < (symmetricForecast q hq₀ hq₁ i).pmf s := by
      rw [symmetricForecast_pmf]
      split <;> linarith [lt_of_le_of_ne hq₀ (Ne.symm hq)]
    rw [(Growers.noisy _ hfull).interval]
    simp only [worst, Finset.sup'_const, Set.mem_Icc, hg₁, and_true, sub_zero]
    by_cases hg : g = 1
    · simp [best, hg]
    · have hlt : g < 1 := lt_of_le_of_ne hg₁ hg
      have hp : 0 < q := lt_of_le_of_ne hq₀ (Ne.symm hq)
      simp [best, hg, not_le_of_gt hlt]
      linarith

end GrowerChance

end MathEconLib.Examples.ForecastFunding.Chance
