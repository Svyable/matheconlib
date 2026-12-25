/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLibTest.Fidelity.OccupancySourceSpec
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fidelity ledger for the constrained-occupancy theorems

Each definition beneath the constrained-occupancy theorems (`isOccupancy_occupancyMeasure`,
`occupancyMeasure_policyOf`, `exists_policy_iff_exists_occupancy`, `pair_le_dualBound`,
`pair_eq_dualBound_iff`, `policyOf_optimal_of_certificate`) is checked against the
frozen source tests of `OccupancySourceSpec`, following the Golden Library verification
method (Anthropic and David Jordan, December 2026): the library definition meets the
tests, a planted wrong definition of the same type fails them, and a nondegenerate
witness exercises the definition on the two-state test problem.

Two findings about the frozen tests themselves are recorded as theorems.
* The `negative_price` test of `DualFeasTest` does not isolate the sign condition on
  prices: a dual-feasibility predicate that forgets `p ≥ 0` also rejects that instance
  (through a negative slack), so only the `formula` clause catches it.
* The `witness` clauses of `PairSpec` and `ReadOffSpec` use the uniform test occupancy,
  so they cannot tell the library from definitions that ignore the occupancy's rows;
  the `formula` and `positive` clauses catch those.
-/

@[expose] public section

namespace MathEconLib.DynamicProgramming.Fidelity.Occupancy

open MathEconLib.Probability MathEconLib.DynamicProgramming NNReal
open MathEconLib.DynamicProgramming.FiniteMarkovDecisionProblem

/-! ### Computing on the test problem -/

theorem testD_feasible_zero : testD.feasible 0 = Finset.univ := by simp [testD]

theorem testD_feasible_one : testD.feasible 1 = {0} := by simp [testD]

theorem testπ_pmf (s : S) (m : testD.feasible s) :
    (testπ s).pmf m = 1 / (testD.feasible s).card := by
  simp [testπ]

theorem testπ_apply (s : S) (m : testD.feasible s) :
    testπ s m = 1 / (testD.feasible s).card := testπ_pmf s m

/-- Averaging over the uniform test policy. -/
theorem sum_testπ (s : S) (g : A → ℝ) :
    ∑ m : testD.feasible s, (testπ s).pmf m * g m =
      (∑ a ∈ testD.feasible s, g a) / (testD.feasible s).card := by
  simp_rw [testπ_pmf, one_div, inv_mul_eq_div, ← Finset.sum_div]
  rw [Finset.sum_coe_sort (testD.feasible s) g]

theorem sum_testπ_zero (g : A → ℝ) :
    ∑ m : testD.feasible 0, (testπ 0).pmf m * g m = (g 0 + g 1) / 2 := by
  rw [sum_testπ, testD_feasible_zero]; simp [Fin.sum_univ_two]

theorem sum_testπ_one (g : A → ℝ) :
    ∑ m : testD.feasible 1, (testπ 1).pmf m * g m = g 0 := by
  rw [sum_testπ, testD_feasible_one]; simp

theorem sum_feas_zero (g : A → ℝ) : ∑ a ∈ testD.feasible 0, g a = g 0 + g 1 := by
  rw [testD_feasible_zero, Fin.sum_univ_two]

theorem sum_feas_one (g : A → ℝ) : ∑ a ∈ testD.feasible 1, g a = g 0 := by
  rw [testD_feasible_one, Finset.sum_singleton]

theorem one_not_feas_one : (1 : A) ∉ testD.feasible 1 := by
  rw [testD_feasible_one]; decide

/-! ### Witnesses forced by the recursive clauses

Each witness below is derived from the recursive clause alone, so any candidate meeting
that clause has the witness value; the library meets it, hence passes the witness. -/

theorem value_forced (V : S → ℝ) (hV : ∀ s, V s =
    ∑ m : testD.feasible s, (testπ s).pmf m *
      (testD.reward s m + (1 / 2 : ℝ≥0) * ∑ j, testD.transitionProb s m j * V j)) :
    V = ![7 / 4, 13 / 4] := by
  have h0 := (hV 0).trans (sum_testπ_zero fun a ↦
    testD.reward 0 a + (1 / 2 : ℝ≥0) * ∑ j, testD.transitionProb 0 a j * V j)
  have h1 := (hV 1).trans (sum_testπ_one fun a ↦
    testD.reward 1 a + (1 / 2 : ℝ≥0) * ∑ j, testD.transitionProb 1 a j * V j)
  simp [testD, Fin.sum_univ_two] at h0 h1
  norm_num at h0 h1
  funext s
  fin_cases s
  · simp; linarith
  · simp; linarith

/-! ### Values -/

/-- The library's `randomizedValue` meets the source description of a policy value. -/
theorem randomizedValue_meets_source :
    ValueSpec (fun D π r β hβ ↦ D.randomizedValue π r β hβ) where
  bellman D π r β hβ s := by
    rw [randomizedValue_eq, FinDist.expect_eq_sum, FinDist.expect_eq_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [smul_eq_mul, expectedContinuation]
    ring
  constant D π c β hβ s := by
    have h1 : (1 : ℝ) - β ≠ 0 := by
      have : (β : ℝ) < 1 := by exact_mod_cast hβ
      linarith
    have := congrFun ((MathEconLib.GameTheory.StrategicGame.StationaryEvaluation.eq_value_of_step_eq
      D.gameRow (D.gameProfile π) (D.gameReward fun _ _ ↦ c) β hβ
      (v := fun _ ↦ c / (1 - (β : ℝ))) (funext fun t ↦ ?_))) s
    · exact this.symm
    · rw [step_game]
      simp only [FinDist.expect_const, expectedContinuation, ← Finset.sum_mul,
        D.transitionProb_sum, one_mul]
      field_simp
      ring
  witness hβ := value_forced _ fun s ↦ by
    rw [randomizedValue_eq, FinDist.expect_eq_sum, FinDist.expect_eq_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [smul_eq_mul, expectedContinuation]
    ring

/-- Planted: the normalized value `(1 - β) V`, a common convention that is not the value
of [Pu, §6.1]. -/
theorem normalizedValue_caught :
    ¬ ValueSpec (fun D π r β hβ s ↦ (1 - (β : ℝ)) * D.randomizedValue π r β hβ s) := by
  intro h
  have hβ : (1 / 2 : ℝ≥0) < 1 := by norm_num
  have hp := h.constant testD testπ 1 (1 / 2) hβ 0
  have hl := randomizedValue_meets_source.constant testD testπ 1 (1 / 2) hβ 0
  rw [hl] at hp
  norm_num at hp

/-! ### State and state-action occupancy -/

theorem state_forced (d : S → ℝ) (hd : ∀ y, d y = (1 - ((1 / 2 : ℝ≥0) : ℝ)) *
    (FinDist.pure (0 : S)).pmf y + (1 / 2 : ℝ≥0) * ∑ s, d s *
      ∑ m : testD.feasible s, (testπ s).pmf m * testD.transitionProb s m y) :
    d = ![3 / 4, 1 / 4] := by
  have key : ∀ y, d y = (1 - ((1 / 2 : ℝ≥0) : ℝ)) * (FinDist.pure (0 : S)).pmf y +
      (1 / 2 : ℝ≥0) * (d 0 * ((testD.transitionProb 0 0 y + testD.transitionProb 0 1 y) / 2) +
        d 1 * testD.transitionProb 1 0 y) := by
    intro y
    rw [hd y, Fin.sum_univ_two, sum_testπ_zero fun a ↦ testD.transitionProb 0 a y,
      sum_testπ_one fun a ↦ testD.transitionProb 1 a y]
  have h0 := key 0
  have h1 := key 1
  simp [testD] at h0 h1
  norm_num at h0 h1
  funext s
  fin_cases s
  · simp; linarith
  · simp; linarith

theorem sum_occupancyMeasure (D : FMDP) (π : Pol D) (ν : FinDist S) (β : ℝ≥0) (hβ : β < 1)
    (s : S) (g : A → ℝ) :
    ∑ a ∈ D.feasible s, D.occupancyMeasure π ν β hβ s a * g a =
      (D.stateOccupancy π ν β hβ).pmf s * ∑ m : D.feasible s, (π s).pmf m * g m := by
  classical
  rw [Finset.mul_sum, ← D.sum_menu s
    (fun m ↦ (D.stateOccupancy π ν β hβ).pmf s * ((π s).pmf m * g m))]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  simp only [occupancyMeasure, ha, dite_true]
  ring

theorem stateOccupancy_flow (D : FMDP) (π : Pol D) (ν : FinDist S) (β : ℝ≥0) (hβ : β < 1)
    (y : S) : (D.stateOccupancy π ν β hβ).pmf y = (1 - (β : ℝ)) * ν.pmf y +
      β * ∑ s, (D.stateOccupancy π ν β hβ).pmf s *
        ∑ m : D.feasible s, (π s).pmf m * D.transitionProb s m y := by
  have h := (D.isOccupancy_occupancyMeasure π ν β hβ).flow y
  rw [D.stateMass_occupancyMeasure] at h
  rw [h]
  simp_rw [sum_occupancyMeasure D π ν β hβ _ fun a ↦ D.transitionProb _ a y]

/-- The library's `stateOccupancy` meets the source description of the discounted state
occupancy. -/
theorem stateOccupancy_meets_source :
    StateOccSpec (fun D π ν β hβ ↦ D.stateOccupancy π ν β hβ) where
  flow := stateOccupancy_flow
  myopic D π ν h0 := FinDist.ext _ _ fun y ↦ by
    rw [stateOccupancy_flow]
    simp
  witness hβ := state_forced _ (stateOccupancy_flow testD testπ _ _ hβ)

/-- Planted: the law one period later, `ν P_π`, the occupancy started at time one
instead of time zero. -/
noncomputable def nextLaw (D : FMDP) (π : Pol D) (ν : FinDist S) : FinDist S :=
  FinDist.finMixture ν fun s ↦ FinDist.finMixture (π s) fun m ↦ D.row s m

/-- The myopic test catches the time-one law: from state `1` of the test problem it
moves half its mass to state `0`. -/
theorem nextLaw_caught :
    ¬ StateOccSpec (fun D π ν (_ : ℝ≥0) (_ : _ < 1) ↦ nextLaw D π ν) := by
  intro h
  have := congrArg (fun d : FinDist S ↦ d.pmf 1)
    (h.myopic testD testπ (FinDist.pure 1) (by norm_num))
  simp only [nextLaw, FinDist.finMixture] at this
  change ∑ s, (FinDist.pure (1 : S)).pmf s *
      ∑ m : testD.feasible s, (testπ s).pmf m * testD.transitionProb s m 1 = _ at this
  rw [Fin.sum_univ_two, sum_testπ_zero fun a ↦ testD.transitionProb 0 a 1,
    sum_testπ_one fun a ↦ testD.transitionProb 1 a 1] at this
  simp [testD] at this

/-- The library's `occupancyMeasure` meets the source description of the state-action
occupation measure. -/
theorem occupancyMeasure_meets_source :
    OccSpec (fun D π ν β hβ ↦ D.occupancyMeasure π ν β hβ) where
  on_menu D π ν β hβ s a ha := by simp [occupancyMeasure, ha]
  factor D π ν β hβ s m := by
    rw [show ∑ a ∈ D.feasible s, D.occupancyMeasure π ν β hβ s a =
      D.stateMass (D.occupancyMeasure π ν β hβ) s from rfl, D.stateMass_occupancyMeasure]
    simp [occupancyMeasure, m.2]
  flow D π ν β hβ := (D.isOccupancy_occupancyMeasure π ν β hβ).flow
  witness hβ := by
    have hd := stateOccupancy_meets_source.witness hβ
    have h0 : stateOccupancy testD testπ (FinDist.pure 0) (1 / 2) hβ 0 = 3 / 4 := by
      simpa using congrFun hd 0
    have h1 : stateOccupancy testD testπ (FinDist.pure 0) (1 / 2) hβ 1 = 1 / 4 := by
      simpa using congrFun hd 1
    funext s a
    fin_cases s <;> fin_cases a <;>
      simp [occupancyMeasure, testD_feasible_zero, testD_feasible_one, testπ_apply] <;>
      linarith

/-- Planted: the unnormalized occupation measure `∑ₜ βᵗ P(Xₜ = s, Aₜ = a)` of [Pu, §6.9],
which omits Altman's factor `1 - β`. -/
theorem unnormalizedOccupancy_caught :
    ¬ OccSpec (fun D π ν β hβ s a ↦ D.occupancyMeasure π ν β hβ s a / (1 - (β : ℝ))) := by
  intro h
  have hβ : (1 / 2 : ℝ≥0) < 1 := by norm_num
  have hp := congrFun (congrFun (h.witness hβ) 0) 0
  have hl := congrFun (congrFun (occupancyMeasure_meets_source.witness hβ) 0) 0
  rw [hl] at hp
  norm_num at hp

/-! ### The flow polytope, state masses and pairings -/

/-- The library's `IsOccupancy` meets the source description of `Q_ν(β)`. -/
theorem isOccupancy_meets_source : PolytopeSpec (fun D ν β x ↦ D.IsOccupancy ν β x) where
  formula D ν β x hm := ⟨fun h ↦ ⟨h.nonneg, h.flow⟩, fun h ↦ ⟨h.1, hm, h.2⟩⟩
  on_menu _ _ _ _ h := h.offMenu
  witness := by
    refine ⟨fun s a ↦ ?_, fun s a ha ↦ ?_, fun t ↦ ?_⟩
    · fin_cases s <;> fin_cases a <;> norm_num
    · fin_cases s <;> fin_cases a <;> simp_all [testD]
    · fin_cases t <;> simp [stateMass, testD, Fin.sum_univ_two] <;> norm_num
  infeasible h := by
    have := h.offMenu 1 1 one_not_feas_one
    norm_num at this
  no_flow h := by
    have := h.flow 1
    simp [stateMass, testD, Fin.sum_univ_two] at this
    norm_num at this

/-- Planted: the flow polytope without the sign constraints. -/
theorem signedFlow_caught :
    ¬ PolytopeSpec (fun D ν β x ↦ OnMenu D x ∧ Flow D ν β x) := by
  intro h
  have hm : OnMenu testD ![![-3 / 2, 3 / 2], ![1, 0]] := by
    intro s a ha
    fin_cases s <;> fin_cases a <;> simp_all [testD]
  have hf : Flow testD (FinDist.pure 0) (1 / 2) ![![-3 / 2, 3 / 2], ![1, 0]] := by
    intro t
    fin_cases t <;> simp [testD, Fin.sum_univ_two] <;> norm_num
  have := ((h.formula _ _ _ _ hm).mp ⟨hm, hf⟩).1 0 0
  norm_num at this

/-- The library's `stateMass` meets the source description of a state's mass. -/
theorem stateMass_meets_source : MassSpec (fun D x s ↦ D.stateMass x s) where
  formula _ _ _ _ := rfl
  witness := by simp [stateMass, testD, Fin.sum_univ_two]; norm_num

/-- Planted: the average over the menu instead of the sum. -/
theorem averageMass_caught :
    ¬ MassSpec (fun D x s ↦ (∑ a ∈ D.feasible s, x s a) / (D.feasible s).card) := by
  intro h
  have := h.witness
  simp [testD, Fin.sum_univ_two] at this
  norm_num at this

/-- The library's `pair` meets the source description of `⟨x, r⟩`. -/
theorem pair_meets_source : PairSpec (fun D x r ↦ D.pair x r) where
  formula _ _ _ _ := rfl
  witness := by simp [pair, testD, Fin.sum_univ_two]; norm_num

/-- Planted: the uniform-policy shortcut `∑ₛ (∑ₐ x(s, a)) (avg r(s, ·))`, which reads
only the state masses of `x`. -/
noncomputable def uniformPair (D : FMDP) (x r : S → A → ℝ) : ℝ :=
  ∑ s, (∑ a ∈ D.feasible s, x s a) * ((∑ a ∈ D.feasible s, r s a) / (D.feasible s).card)

/-- Finding: the witness clause of `PairSpec` cannot catch the uniform shortcut, because
the test occupancy splits state `0` evenly. -/
theorem uniformPair_passes_witness :
    uniformPair testD ![![3 / 8, 3 / 8], ![1 / 4, 0]] testD.reward = 7 / 8 := by
  simp [uniformPair, testD, Fin.sum_univ_two]; norm_num

/-- The formula clause catches it on the always-fund occupancy. -/
theorem uniformPair_caught : ¬ PairSpec uniformPair := by
  intro h
  have hm : OnMenu testD ![![0, 3 / 5], ![2 / 5, 0]] := by
    intro s a ha
    fin_cases s <;> fin_cases a <;> simp_all [testD]
  have := h.formula testD _ (testCost 0) hm
  simp [uniformPair, testCost, testD, Fin.sum_univ_two] at this

/-- The library's `policyOf` meets the source description of the read-off policy. -/
theorem policyOf_meets_source :
    ReadOffSpec (fun D x hx f ↦ D.policyOf x hx f) where
  positive D x hx f s h m := D.policyOf_pmf_of_pos x hx f h m
  zero D x hx f s h := D.policyOf_of_not_pos x hx f (by
    rw [show D.stateMass x s = 0 from h]; exact lt_irrefl 0)
  witness hx m := by
    have hpos : 0 < testD.stateMass ![![3 / 8, 3 / 8], ![1 / 4, 0]] 0 := by
      simp [stateMass, testD, Fin.sum_univ_two]
    rw [testD.policyOf_pmf_of_pos _ hx _ hpos]
    obtain ⟨a, ha⟩ := m
    fin_cases a <;> simp [stateMass, testD, Fin.sum_univ_two] <;> norm_num

/-- Finding: the witness clause of `ReadOffSpec` cannot catch a read-off that ignores
`x` and plays the fallback, since the fallback there is the uniform test policy. -/
theorem fallbackOnly_passes_witness (m : testD.feasible 0) : (testπ 0).pmf m = 1 / 2 := by
  rw [testπ_pmf, testD_feasible_zero]; simp

/-- The positive-row clause catches it on the always-fund occupancy. -/
theorem fallbackOnly_caught : ¬ ReadOffSpec (fun _ _ _ f ↦ f) := by
  intro h
  have hx : ∀ s a, 0 ≤ (![![0, 3 / 5], ![2 / 5, 0]] : S → A → ℝ) s a := by
    intro s a; fin_cases s <;> fin_cases a <;> norm_num
  have h1 : (1 : A) ∈ testD.feasible 0 := by simp [testD_feasible_zero]
  have := h.positive testD _ hx testπ 0 (by simp [testD, Fin.sum_univ_two]) ⟨1, h1⟩
  rw [fallbackOnly_passes_witness] at this
  simp [testD, Fin.sum_univ_two] at this

/-! ### The Lagrangian and the dual program -/

/-- The library's `lagrangian` meets the source description of the Lagrangian problem. -/
theorem lagrangian_meets_source (ι : Type) [Fintype ι] :
    LagrangianSpec ι (fun D c p ↦ D.lagrangian c p) where
  reward _ _ _ _ _ := rfl
  transition _ _ _ := rfl
  feasible _ _ _ := rfl

/-- Planted: priced resource use added to the reward instead of subtracted. -/
theorem subsidyLagrangian_caught :
    ¬ LagrangianSpec (Fin 1) (fun D c p ↦ D.replaceReward fun s a ↦
      D.reward s a + ∑ i, p i * c i s a) := by
  intro h
  have := h.reward testD testCost (fun _ ↦ 1) 0 1
  simp [replaceReward, testD, testCost] at this

/-- The library's `dualBound` meets the source description of the dual objective. -/
theorem dualBound_meets_source (ι : Type) [Fintype ι] :
    DualObjSpec ι (fun _ ν β b p v ↦ dualBound ν β b p v) where
  formula D ν β b p v := by
    simp only [dualBound, FinDist.expect_eq_sum, smul_eq_mul]

/-- Planted: the dual objective without the normalizing factor `1 - β` (the dual of the
unnormalized program, paired with the normalized primal). -/
theorem unnormalizedDual_caught :
    ¬ DualObjSpec (Fin 1) (fun _ ν _ b p v ↦ ∑ s, ν.pmf s * v s + ∑ i, p i * b i) := by
  intro h
  have := h.formula testD (FinDist.pure 0) (1 / 2) 0 0 fun _ ↦ 1
  simp at this
  norm_num at this

/-- The library's `slack` is the source slack. -/
theorem slack_eq_srcSlack {ι : Type} [Fintype ι] (D : FMDP) (β : ℝ≥0) (c : ι → S → A → ℝ)
    (p : ι → ℝ) (v : S → ℝ) (s : S) (a : A) : D.slack β c p v s a = srcSlack D β c p v s a := by
  rw [slack_eq, srcSlack, expectedContinuation]
  ring

/-- The library's `slack` meets the source description of the dual slack. -/
theorem slack_meets_source (ι : Type) [Fintype ι] :
    SlackSpec ι (fun D β c p v s a ↦ D.slack β c p v s a) where
  formula := slack_eq_srcSlack

/-- Planted: the recentered reward itself, the slack with its sign flipped. -/
theorem flippedSlack_caught :
    ¬ SlackSpec (Fin 1) (fun D β c p v s a ↦ -D.slack β c p v s a) := by
  intro h
  have := h.formula testD (1 / 2) testCost 0 0 1 0
  rw [slack_eq_srcSlack] at this
  simp [srcSlack, testD] at this
  norm_num at this

theorem dualFeasible_iff {ι : Type} [Fintype ι] (D : FMDP) (β : ℝ≥0) (c : ι → S → A → ℝ)
    (p : ι → ℝ) (v : S → ℝ) : D.DualFeasible β c p v ↔
      (∀ i, 0 ≤ p i) ∧ ∀ s, ∀ a ∈ D.feasible s, 0 ≤ srcSlack D β c p v s a := by
  simp only [DualFeasible, slack_eq_srcSlack]

/-- The library's `DualFeasible` meets the source description of dual feasibility. -/
theorem dualFeasible_meets_source (ι : Type) [Fintype ι] :
    DualFeasSpec ι (fun D β c p v ↦ D.DualFeasible β c p v) where
  formula := dualFeasible_iff

/-- Slack values on the test problem with one cost. -/
theorem srcSlack_test (p : ℝ) (v : S → ℝ) :
    srcSlack testD (1 / 2) testCost (fun _ ↦ p) v 0 0 = v 0 - v 0 / 2 ∧
    srcSlack testD (1 / 2) testCost (fun _ ↦ p) v 0 1 = v 0 - (1 - p + v 1 / 2) ∧
    srcSlack testD (1 / 2) testCost (fun _ ↦ p) v 1 0 = v 1 - (2 + (v 0 / 2 + v 1 / 2) / 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [srcSlack, testD, testCost, Fin.sum_univ_two] <;> ring

theorem forall_feas_test (P : S → A → Prop) :
    (∀ s, ∀ a ∈ testD.feasible s, P s a) ↔ P 0 0 ∧ P 0 1 ∧ P 1 0 := by
  constructor
  · intro h
    exact ⟨h 0 0 (by simp [testD]), h 0 1 (by simp [testD]), h 1 0 (by simp [testD])⟩
  · rintro ⟨h00, h01, h10⟩ s a ha
    fin_cases s <;> fin_cases a <;> simp_all [testD]

/-- The library's `DualFeasible` passes the test instance. -/
theorem dualFeasible_test : DualFeasTest (fun D β c p v ↦ D.DualFeasible β c p v) where
  witness := by
    rw [dualFeasible_iff, forall_feas_test]
    obtain ⟨h1, h2, h3⟩ := srcSlack_test 1 ![8 / 5, 16 / 5]
    rw [h1, h2, h3]
    norm_num
  zero_table := by
    rw [dualFeasible_iff, forall_feas_test]
    obtain ⟨-, -, h3⟩ := srcSlack_test 1 ![0, 0]
    rw [h3]
    norm_num
  negative_price := by
    rw [dualFeasible_iff]
    rintro ⟨hp, -⟩
    norm_num at hp

/-- Planted: dual feasibility without the sign condition on prices. -/
def unsignedDualFeasible {ι : Type} [Fintype ι] (D : FMDP) (β : ℝ≥0) (c : ι → S → A → ℝ)
    (p : ι → ℝ) (v : S → ℝ) : Prop :=
  ∀ s, ∀ a ∈ D.feasible s, 0 ≤ D.slack β c p v s a

/-- Finding: the frozen `negative_price` test does not isolate the sign condition. The
unsigned predicate also rejects that instance, through a negative slack at `(0, 1)`, so
`DualFeasTest` alone cannot catch it. -/
theorem unsignedDualFeasible_passes_test : DualFeasTest unsignedDualFeasible where
  witness := by
    rw [unsignedDualFeasible]
    simp only [slack_eq_srcSlack]
    rw [forall_feas_test]
    obtain ⟨h1, h2, h3⟩ := srcSlack_test 1 ![8 / 5, 16 / 5]
    rw [h1, h2, h3]
    norm_num
  zero_table := by
    rw [unsignedDualFeasible]
    simp only [slack_eq_srcSlack]
    rw [forall_feas_test]
    obtain ⟨-, -, h3⟩ := srcSlack_test 1 ![0, 0]
    rw [h3]
    norm_num
  negative_price := by
    rw [unsignedDualFeasible]
    simp only [slack_eq_srcSlack]
    rw [forall_feas_test]
    obtain ⟨-, h2, -⟩ := srcSlack_test (-1) ![8 / 5, 16 / 5]
    rw [h2]
    norm_num

/-- The formula clause catches it: price `-1` with the table `(100, 100)` has
nonnegative slack everywhere. -/
theorem unsignedDualFeasible_caught : ¬ DualFeasSpec (Fin 1) unsignedDualFeasible := by
  intro h
  have := (h.formula testD (1 / 2) testCost (fun _ ↦ -1) ![100, 100]).mp (by
    rw [unsignedDualFeasible]
    simp only [slack_eq_srcSlack]
    rw [forall_feas_test]
    obtain ⟨h1, h2, h3⟩ := srcSlack_test (-1) ![100, 100]
    rw [h1, h2, h3]
    norm_num)
  have := this.1 0
  norm_num at this

/-- The library's `PrimalFeasible` meets the source description of primal feasibility. -/
theorem primalFeasible_meets_source (ι : Type) [Fintype ι] :
    PrimalFeasSpec ι (fun D ν β c b x ↦ D.PrimalFeasible ν β c b x) where
  formula D ν β c b x hm := by
    rw [PrimalFeasible, isOccupancy_meets_source.formula D ν β x hm]
    rfl

/-- The always-fund occupancy `((0, 3/5), (2/5, 0))` from state `0` at `β = 1/2`. -/
theorem fund_isOccupancy :
    testD.IsOccupancy (FinDist.pure 0) (1 / 2) ![![0, 3 / 5], ![2 / 5, 0]] := by
  refine ⟨fun s a ↦ ?_, fun s a ha ↦ ?_, fun t ↦ ?_⟩
  · fin_cases s <;> fin_cases a <;> norm_num
  · fin_cases s <;> fin_cases a <;> simp_all [testD]
  · fin_cases t <;> simp [stateMass, testD, Fin.sum_univ_two] <;> norm_num

/-- Planted: primal feasibility that forgets the budgets. -/
theorem budgetFree_caught :
    ¬ PrimalFeasSpec (Fin 1) (fun D ν β _ _ x ↦ D.IsOccupancy ν β x) := by
  intro h
  have := ((h.formula testD (FinDist.pure 0) (1 / 2) testCost (fun _ ↦ 1 / 2) _
    fund_isOccupancy.offMenu).mp fund_isOccupancy).2 0
  simp [testCost, testD, Fin.sum_univ_two] at this
  norm_num at this

theorem complementarySlack_iff {ι : Type} [Fintype ι] (D : FMDP) (β : ℝ≥0)
    (c : ι → S → A → ℝ) (b p : ι → ℝ) (v : S → ℝ) (x : S → A → ℝ) :
    D.ComplementarySlack β c b p v x ↔
      (∀ s, ∀ a ∈ D.feasible s, x s a * srcSlack D β c p v s a = 0) ∧
        ∀ i, p i * (b i - ∑ s, ∑ a ∈ D.feasible s, x s a * c i s a) = 0 := by
  simp only [ComplementarySlack, slack_eq_srcSlack, pair]

/-- The library's `ComplementarySlack` meets the source description. -/
theorem complementarySlack_meets_source (ι : Type) [Fintype ι] :
    CompSlackSpec ι (fun D β c b p v x ↦ D.ComplementarySlack β c b p v x) where
  formula D β c b p v x _ := complementarySlack_iff D β c b p v x

/-- The library's `ComplementarySlack` passes the test instance. -/
theorem complementarySlack_test :
    CompSlackTest (fun D β c b p v x ↦ D.ComplementarySlack β c b p v x) where
  witness := by
    rw [complementarySlack_iff, forall_feas_test]
    obtain ⟨h1, h2, h3⟩ := srcSlack_test 1 ![8 / 5, 16 / 5]
    rw [h1, h2, h3]
    refine ⟨by norm_num, fun i ↦ ?_⟩
    simp [testCost, testD, Fin.sum_univ_two]
  loose_budget := by
    rw [complementarySlack_iff]
    rintro ⟨-, h⟩
    have := h 0
    simp [testCost, testD, Fin.sum_univ_two] at this
    norm_num at this

/-- Planted: complementary slackness without the budget clause. -/
def occupancyOnlySlack {ι : Type} [Fintype ι] (D : FMDP) (β : ℝ≥0) (c : ι → S → A → ℝ)
    (_b p : ι → ℝ) (v : S → ℝ) (x : S → A → ℝ) : Prop :=
  ∀ s, ∀ a ∈ D.feasible s, x s a * D.slack β c p v s a = 0

/-- The loose-budget test catches it. -/
theorem occupancyOnlySlack_caught : ¬ CompSlackTest occupancyOnlySlack := by
  intro h
  apply h.loose_budget
  intro s a ha
  rw [slack_eq_srcSlack]
  exact ((complementarySlack_iff _ _ _ _ _ _ _).mp complementarySlack_test.witness).1 s a ha

/-! ### Witnesses for the formula-only entries, end to end -/

/-- Witness: pricing the funding cost at `1` cancels the funding reward. -/
theorem lagrangian_witness :
    (testD.lagrangian testCost fun _ ↦ 1).reward = ![![0, 0], ![2, 0]] := by
  funext s a
  fin_cases s <;> fin_cases a <;> simp [lagrangian, replaceReward, testD, testCost]

/-- Witness: at price `1` the table `(8/5, 16/5)` binds at both funded pairs and is
loose by `4/5` at staying. -/
theorem slack_witness :
    testD.slack (1 / 2) testCost (fun _ ↦ 1) ![8 / 5, 16 / 5] 0 0 = 4 / 5 ∧
    testD.slack (1 / 2) testCost (fun _ ↦ 1) ![8 / 5, 16 / 5] 0 1 = 0 ∧
    testD.slack (1 / 2) testCost (fun _ ↦ 1) ![8 / 5, 16 / 5] 1 0 = 0 := by
  simp only [slack_eq_srcSlack]
  obtain ⟨h1, h2, h3⟩ := srcSlack_test 1 ![8 / 5, 16 / 5]
  rw [h1, h2, h3]
  norm_num

/-- Witness, end to end through #211's certificate theorem: with budget `3/5` on the
funding cost, the always-fund occupancy earns `7/5`, the dual objective of price `1` and
table `(8/5, 16/5)` is `7/5`, and `pair_le_of_certificate` bounds every budget-feasible
occupancy by `7/5`. -/
theorem certificate_witness :
    testD.pair ![![0, 3 / 5], ![2 / 5, 0]] testD.reward = 7 / 5 ∧
    dualBound (FinDist.pure (0 : S)) (1 / 2) (fun _ : Fin 1 ↦ 3 / 5) (fun _ ↦ 1)
      ![8 / 5, 16 / 5] = 7 / 5 ∧
    ∀ x, testD.PrimalFeasible (FinDist.pure 0) (1 / 2) testCost (fun _ ↦ 3 / 5) x →
      testD.pair x testD.reward ≤ 7 / 5 := by
  have hpair : testD.pair ![![0, 3 / 5], ![2 / 5, 0]] testD.reward = 7 / 5 := by
    simp [pair, testD, Fin.sum_univ_two]; norm_num
  refine ⟨hpair, ?_, fun x hx ↦ ?_⟩
  · simp [dualBound, FinDist.expect_eq_sum]; norm_num
  · have hstar : testD.PrimalFeasible (FinDist.pure 0) (1 / 2) testCost (fun _ ↦ 3 / 5)
        ![![0, 3 / 5], ![2 / 5, 0]] :=
      ⟨fund_isOccupancy, fun _ ↦ by simp [pair, testCost, testD, Fin.sum_univ_two]⟩
    rw [← hpair]
    exact testD.pair_le_of_certificate hstar dualFeasible_test.witness
      complementarySlack_test.witness hx

/-! ### Summary -/

/-- Every definition beneath the constrained-occupancy theorems meets its frozen source
tests. -/
theorem occupancy_definitions_meet_sources :
    ValueSpec (fun D π r β hβ ↦ D.randomizedValue π r β hβ) ∧
    StateOccSpec (fun D π ν β hβ ↦ D.stateOccupancy π ν β hβ) ∧
    OccSpec (fun D π ν β hβ ↦ D.occupancyMeasure π ν β hβ) ∧
    PolytopeSpec (fun D ν β x ↦ D.IsOccupancy ν β x) ∧
    MassSpec (fun D x s ↦ D.stateMass x s) ∧
    PairSpec (fun D x r ↦ D.pair x r) ∧
    ReadOffSpec (fun D x hx f ↦ D.policyOf x hx f) ∧
    LagrangianSpec (Fin 1) (fun D c p ↦ D.lagrangian c p) ∧
    DualObjSpec (Fin 1) (fun _ ν β b p v ↦ dualBound ν β b p v) ∧
    SlackSpec (Fin 1) (fun D β c p v s a ↦ D.slack β c p v s a) ∧
    DualFeasSpec (Fin 1) (fun D β c p v ↦ D.DualFeasible β c p v) ∧
    DualFeasTest (fun D β c p v ↦ D.DualFeasible β c p v) ∧
    PrimalFeasSpec (Fin 1) (fun D ν β c b x ↦ D.PrimalFeasible ν β c b x) ∧
    CompSlackSpec (Fin 1) (fun D β c b p v x ↦ D.ComplementarySlack β c b p v x) ∧
    CompSlackTest (fun D β c b p v x ↦ D.ComplementarySlack β c b p v x) :=
  ⟨randomizedValue_meets_source, stateOccupancy_meets_source, occupancyMeasure_meets_source,
    isOccupancy_meets_source, stateMass_meets_source, pair_meets_source, policyOf_meets_source,
    lagrangian_meets_source _, dualBound_meets_source _, slack_meets_source _,
    dualFeasible_meets_source _, dualFeasible_test, primalFeasible_meets_source _,
    complementarySlack_meets_source _, complementarySlack_test⟩

/-- Every planted wrong definition fails its frozen source tests. -/
theorem occupancy_planted_definitions_caught :
    ¬ ValueSpec (fun D π r β hβ s ↦ (1 - (β : ℝ)) * D.randomizedValue π r β hβ s) ∧
    ¬ StateOccSpec (fun D π ν (_ : ℝ≥0) (_ : _ < 1) ↦ nextLaw D π ν) ∧
    ¬ OccSpec (fun D π ν β hβ s a ↦ D.occupancyMeasure π ν β hβ s a / (1 - (β : ℝ))) ∧
    ¬ PolytopeSpec (fun D ν β x ↦ OnMenu D x ∧ Flow D ν β x) ∧
    ¬ MassSpec (fun D x s ↦ (∑ a ∈ D.feasible s, x s a) / (D.feasible s).card) ∧
    ¬ PairSpec uniformPair ∧
    ¬ ReadOffSpec (fun _ _ _ f ↦ f) ∧
    ¬ LagrangianSpec (Fin 1) (fun D c p ↦ D.replaceReward fun s a ↦
      D.reward s a + ∑ i, p i * c i s a) ∧
    ¬ DualObjSpec (Fin 1) (fun _ ν _ b p v ↦ ∑ s, ν.pmf s * v s + ∑ i, p i * b i) ∧
    ¬ SlackSpec (Fin 1) (fun D β c p v s a ↦ -D.slack β c p v s a) ∧
    ¬ DualFeasSpec (Fin 1) unsignedDualFeasible ∧
    ¬ PrimalFeasSpec (Fin 1) (fun D ν β _ _ x ↦ D.IsOccupancy ν β x) ∧
    ¬ CompSlackTest occupancyOnlySlack :=
  ⟨normalizedValue_caught, nextLaw_caught, unnormalizedOccupancy_caught, signedFlow_caught,
    averageMass_caught, uniformPair_caught, fallbackOnly_caught, subsidyLagrangian_caught,
    unnormalizedDual_caught, flippedSlack_caught, unsignedDualFeasible_caught,
    budgetFree_caught, occupancyOnlySlack_caught⟩

end MathEconLib.DynamicProgramming.Fidelity.Occupancy

end
