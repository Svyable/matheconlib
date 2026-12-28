/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.DynamicProgramming.Bellman
public import MathEconLib.GameTheory.Adoption
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Two model demos for the tipping-points lane

Demo (i): network threshold adoption on the path graph `0—1—2—3` over
`Fin 4`. The exact tipping subsidy is `sStar = 1`, proved by the certificate
of `MathEconLib.GameTheory.AdoptionGame`: full cascade at `1`, and the
cascade from `∅` at any `s < 1` stays inside `{0}` (soundness, trunk T1),
so it is not full.

Demo (ii): a dynamic adoption problem on the fork-main
`FiniteDecisionProblem` Bellman API (`MathEconLib/DynamicProgramming/Bellman.lean`):
states are adoption levels `Fin 3`, actions are invest / not, investing costs
`1/2`, moves the level up by one (capped at `2`), and the reward is the level
minus the investment cost, discounted at `β = 1/2`. The Bellman maximizer
policy is the threshold policy "invest iff level < 2", verified on the
concrete instance by finite case analysis. This is a finite instance in the
shape of the general monotone-greedy theorem of upstream PR #929
(Svyable, *select monotone least and greatest greedy actions*), which is
**open upstream and not imported here**; #929 is the general result, this is
its concrete shadow.
-/

@[expose] public section

open MathEconLib.GameTheory
open scoped NNReal

namespace MathEconLibExamples.TippingPoints

/-! ### Demo (i): network threshold adoption on the path `0—1—2—3` -/

/-- Neighbors in the path graph `0—1—2—3`. -/
def nb (i : Fin 4) : Finset (Fin 4) :=
  if i = 0 then {1} else if i = 1 then {0, 2} else if i = 2 then {1, 3} else {2}

/-- Adoption thresholds: agent `0` needs no adopted neighbor, agent `1` needs
two, agents `2` and `3` need one. -/
def thr (i : Fin 4) : ℚ :=
  if i = 0 then 0 else if i = 1 then 2 else 1

/-- The number of adopted neighbors of `i` at configuration `X`, as a
rational, via the indicator sum over the neighbor finset. -/
noncomputable def adoptedNeighbors (i : Fin 4) (X : Set (Fin 4)) : ℚ :=
  ∑ j ∈ nb i, X.indicator (fun _ => (1 : ℚ)) j

theorem adoptedNeighbors_mono (i : Fin 4) : Monotone (adoptedNeighbors i) := by
  intro X Y hXY
  unfold adoptedNeighbors
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : j ∈ X
  · rw [Set.indicator_of_mem hj, Set.indicator_of_mem (hXY hj)]
  · rw [Set.indicator_of_notMem hj]
    by_cases hjY : j ∈ Y
    · rw [Set.indicator_of_mem hjY]; exact zero_le_one
    · rw [Set.indicator_of_notMem hjY]

/-- The network threshold adoption game: gain is the number of adopted
neighbors minus the threshold. -/
noncomputable def networkGame : AdoptionGame (Fin 4) where
  gain i := ⟨fun X => adoptedNeighbors i X - thr i, fun X Y hXY => by
    show adoptedNeighbors i X - thr i ≤ adoptedNeighbors i Y - thr i
    have h := adoptedNeighbors_mono i hXY
    linarith⟩

theorem networkGame_gain_apply (i : Fin 4) (X : Set (Fin 4)) :
    networkGame.gain i X = adoptedNeighbors i X - thr i := rfl

/-- The stages of the cascade at subsidy `1`: `A 0 = ∅`, `A 1 = {0}`,
`A 2 = {0,1}`, `A 3 = {0,1,2}`, then everyone. -/
def stage (k : ℕ) : Set (Fin 4) :=
  if k = 0 then ∅ else if k = 1 then {0} else if k = 2 then {0, 1}
  else if k = 3 then {0, 1, 2} else ⊤

/-- Each stage is contained in the next parallel iterate: the new agents of
stage `k + 1` are already adopters of stage `k` or want to adopt there. -/
theorem stage_subset_succ (k : ℕ) (hk : k ≤ 3) :
    stage (k + 1) ⊆ stage k ∪ networkGame.response 1 (stage k) := by
  interval_cases k <;> intro j hj <;> fin_cases j <;>
    simp [stage, AdoptionGame.response, networkGame_gain_apply, adoptedNeighbors,
      nb, thr, Set.indicator_of_mem, Set.indicator_of_notMem] at hj ⊢ <;>
    norm_num at hj ⊢

theorem stage_subset_iterate (k : ℕ) (hk : k ≤ 4) :
    stage k ⊆ (networkGame.cascadeOperator 1).iterateFrom ∅ k := by
  induction k with
  | zero => exact Set.empty_subset _
  | succ k ih =>
    have ih' := ih (by omega)
    calc stage (k + 1)
        ⊆ stage k ∪ networkGame.response 1 (stage k) :=
          stage_subset_succ k (by omega)
      _ ⊆ (networkGame.cascadeOperator 1).iterateFrom ∅ k ∪
            networkGame.response 1
              ((networkGame.cascadeOperator 1).iterateFrom ∅ k) :=
          Set.union_subset_union ih'
            (networkGame.response_mono 1 ih')
      _ = (networkGame.cascadeOperator 1).iterateFrom ∅ (k + 1) := by
          rw [(networkGame.cascadeOperator 1).iterateFrom_succ,
            networkGame.cascadeOperator_toFun, Set.empty_union]

/-- At subsidy `1` the cascade from `∅` is full. -/
theorem networkGame_cascade_one : networkGame.cascade 1 ∅ = ⊤ := by
  apply Set.eq_univ_of_forall
  intro i
  have h4 : stage 4 ⊆ (networkGame.cascadeOperator 1).iterateFrom ∅ 4 :=
    stage_subset_iterate 4 le_rfl
  have h5 : (networkGame.cascadeOperator 1).iterateFrom ∅ 4 ⊆
      networkGame.cascade 1 ∅ := by
    rw [networkGame.cascade_eq_iterateFrom]
    exact (networkGame.cascadeOperator 1).iterateFrom_mono ∅ (by norm_num)
  have hi : i ∈ stage 4 := by simp [stage]
  exact h5 (h4 hi)

/-- Inside any subset of `{0}`, the adopted-neighbor count of every agent
other than `0` is at most the count forced by agent `0` alone, and each such
agent's gain is at most `-1`. -/
theorem networkGame_gain_le_of_subset_singleton {Y : Set (Fin 4)}
    (hY : Y ⊆ {0}) {i : Fin 4} (hi : i ≠ 0) :
    networkGame.gain i Y ≤ -1 := by
  have h2 : (2 : Fin 4) ∉ Y := fun h => by
    have := hY h
    simp at this
  have h1 : (1 : Fin 4) ∉ Y := fun h => by
    have := hY h
    simp at this
  have h3 : (3 : Fin 4) ∉ Y := fun h => by
    have := hY h
    simp at this
  have hind : ∀ j : Fin 4, j ≠ 0 → Y.indicator (fun _ => (1 : ℚ)) j = 0 := by
    intro j hj
    apply Set.indicator_of_notMem
    intro hjY
    have := hY hjY
    simp at this
    exact hj (by simpa using this)
  have hind0 : Y.indicator (fun _ => (1 : ℚ)) 0 ≤ 1 := by
    by_cases h0 : (0 : Fin 4) ∈ Y
    · rw [Set.indicator_of_mem h0]
    · rw [Set.indicator_of_notMem h0]; exact zero_le_one
  fin_cases i
  · exact absurd rfl hi
  · change networkGame.gain 1 Y ≤ -1
    rw [networkGame_gain_apply, adoptedNeighbors]
    have hnb : nb 1 = {0, 2} := by decide
    rw [hnb, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 2), hind 2 (by decide),
      add_zero]
    have hthr : thr 1 = 2 := by decide
    rw [hthr]
    linarith
  · change networkGame.gain 2 Y ≤ -1
    rw [networkGame_gain_apply, adoptedNeighbors]
    have hnb : nb 2 = {1, 3} := by decide
    rw [hnb, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 3), hind 1 (by decide),
      hind 3 (by decide), add_zero]
    have hthr : thr 2 = 1 := by decide
    rw [hthr]
    norm_num
  · change networkGame.gain 3 Y ≤ -1
    rw [networkGame_gain_apply, adoptedNeighbors]
    have hnb : nb 3 = {2} := by decide
    rw [hnb, Finset.sum_singleton, hind 2 (by decide)]
    have hthr : thr 3 = 1 := by decide
    rw [hthr]
    norm_num

/-- Sharpness: at any subsidy `s < 1`, the cascade from `∅` stays inside
`{0}` (trunk T1 soundness with truth set `{0}`). -/
theorem networkGame_cascade_subset_of_lt_one {s : ℚ} (hs : s < 1) :
    networkGame.cascade s ∅ ⊆ {0} := by
  apply networkGame.cascade_subset_of_forall_subset (Set.empty_subset _)
  intro Y hY i hi
  by_cases hi0 : i = 0
  · rw [hi0]; exact Set.mem_singleton 0
  · have hle := networkGame_gain_le_of_subset_singleton hY hi0
    have hi' : (0 : ℚ) ≤ networkGame.gain i Y + s := hi
    linarith

theorem networkGame_cascade_ne_univ_of_lt_one {s : ℚ} (hs : s < 1) :
    networkGame.cascade s ∅ ≠ ⊤ := by
  intro hfull
  have hsub := networkGame_cascade_subset_of_lt_one hs
  have h1 : (1 : Fin 4) ∈ networkGame.cascade s ∅ := by
    rw [hfull]; exact Set.mem_univ 1
  have := hsub h1
  simp at this

/-- The exact tipping point of the network game is `sStar = 1`, certified by
the tipping-point certificate: `1` is a critical candidate (`-gain 1 {0}`),
the cascade at `1` is full, and no smaller candidate is full. -/
theorem networkGame_isTippingPoint_one : networkGame.IsTippingPoint 1 := by
  refine ⟨?_, networkGame_cascade_one, ?_⟩
  · have h1 : networkGame.gain 1 {0} = -1 := by
      rw [networkGame_gain_apply, adoptedNeighbors]
      have hnb : nb 1 = {0, 2} := by decide
      rw [hnb, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 2)]
      rw [Set.indicator_of_mem (by simp : (0 : Fin 4) ∈ ({0} : Set (Fin 4))),
        Set.indicator_of_notMem (by simp : (2 : Fin 4) ∉ ({0} : Set (Fin 4)))]
      have hthr : thr 1 = 2 := by decide
      rw [hthr]
      norm_num
    have h2 : (1 : ℚ) = - networkGame.gain 1 {0} := by rw [h1]; norm_num
    rw [h2]
    exact networkGame.neg_gain_mem_candidates 1 {0}
  · intro c _ hc
    by_contra hlt
    push Not at hlt
    exact networkGame_cascade_ne_univ_of_lt_one hlt hc

/-! ### Demo (ii): dynamic adoption — a threshold Bellman policy -/

open MathEconLib.DynamicProgramming

/-- The dynamic adoption problem: states are adoption levels `0, 1, 2`;
action `1` invests (cost `1/2`, level rises by one, capped at `2`), action
`0` waits. Reward is the level minus the investment cost. -/
noncomputable def adoptionDP : FiniteDecisionProblem (Fin 3) (Fin 2) where
  feasible _ := Finset.univ
  feasible_nonempty _ := Finset.univ_nonempty
  reward s a := (s : ℝ) - (if a = 1 then (1 / 2 : ℝ) else 0)
  transition s a :=
    if s = 0 then (if a = 1 then 1 else 0)
    else if s = 1 then (if a = 1 then 2 else 1)
    else 2

/-- The candidate value function: `v = (3/4, 5/2, 4)`. -/
noncomputable def adoptionValue (s : Fin 3) : ℝ :=
  if s = 0 then 3 / 4 else if s = 1 then 5 / 2 else 4

/-- The threshold policy: invest exactly below the top level. -/
def adoptionPolicy (s : Fin 3) : Fin 2 := if s = 2 then 0 else 1

/-- The discount factor `β = 1/2`. -/
noncomputable def adoptionBeta : ℝ≥0 := ⟨1 / 2, by norm_num⟩

theorem adoptionBeta_coe : (adoptionBeta : ℝ) = 1 / 2 := rfl

theorem adoptionPolicy_maximizes (s : Fin 3) (b : Fin 2)
    (hb : b ∈ adoptionDP.feasible s) :
    adoptionDP.objective adoptionBeta adoptionValue s b ≤
      adoptionDP.objective adoptionBeta adoptionValue s (adoptionPolicy s) := by
  fin_cases s <;> fin_cases b <;>
    simp [adoptionDP, FiniteDecisionProblem.objective, adoptionValue,
      adoptionPolicy, adoptionBeta_coe] <;> norm_num

theorem adoptionValue_bellman_fixed :
    adoptionDP.bellman adoptionBeta adoptionValue = adoptionValue := by
  funext s
  rw [adoptionDP.bellman_eq_of_isMax adoptionBeta adoptionValue s
    (Finset.mem_univ _) (fun b hb => adoptionPolicy_maximizes s b hb)]
  fin_cases s <;>
    simp [adoptionDP, FiniteDecisionProblem.objective, adoptionValue,
      adoptionPolicy, adoptionBeta_coe] <;> norm_num

/-- The candidate value is the Bellman value function. -/
theorem adoptionValue_eq_valueFunction :
    adoptionValue =
      adoptionDP.valueFunction adoptionBeta (by
        change (⟨1 / 2, by norm_num⟩ : ℝ≥0) < 1
        exact_mod_cast (by norm_num : (1 / 2 : ℝ) < 1)) :=
  adoptionDP.eq_valueFunction adoptionBeta _ adoptionValue_bellman_fixed

/-- **Threshold policy.** The Bellman-optimal policy of the dynamic adoption
problem invests exactly at levels `< 2`: the maximizer selected by
`adoptionPolicy` is a Bellman maximizer at the true value function, and it
is the invest action exactly below the top level. A finite instance in the
shape of upstream #929's general monotone-greedy theorem (open, not
imported). -/
theorem adoption_threshold_policy :
    (∀ s, ∀ b ∈ adoptionDP.feasible s,
      adoptionDP.objective adoptionBeta adoptionValue s b ≤
        adoptionDP.objective adoptionBeta adoptionValue s (adoptionPolicy s)) ∧
    (∀ s : Fin 3, adoptionPolicy s = 1 ↔ s < 2) := by
  refine ⟨adoptionPolicy_maximizes, fun s => ?_⟩
  fin_cases s <;> simp [adoptionPolicy] <;> decide

end MathEconLibExamples.TippingPoints
