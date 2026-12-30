/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.AdaptiveObservation
import Mathlib.Tactic

/-!
# A four-state Bayesian acquisition gap

The prior is uniform on four possible hidden states. Each response observes a
deterministic binary test; the surviving states retain their uniform posterior.
The response law uses the fraction of the current cell answering true. Exactly
two purchases are available; there is no fee. All actions are reversible until
the terminal choice of a guessed state. A fixed query schedule may still use
all responses and stop early. No independence between tests is assumed.
-/

@[expose] public noncomputable section

open MathEconLib.Probability
open MathEconLib.DynamicProgramming.AdaptiveObservation

namespace MathEconLibExamples.BayesianAddress

abbrev Cell := Finset (Fin 4)

/-- The prior support, with equal mass on each state. -/
def root : Cell := {0, 1, 2, 3}

/-- Query 0 identifies the half, query 1 singles out 0, query 2 singles out 2. -/
def read (i : Fin 3) (s : Fin 4) : Bool :=
  if i = 0 then decide (s < 2) else if i = 1 then decide (s = 0) else decide (s = 2)

/-- The posterior support after observing an answer. -/
def next (s : Cell) (i : Fin 3) (r : Bool) : Cell :=
  s.filter (fun x ↦ read i x = r)

/-- The expected success of an optimal guess, conditional on the current cell.
Empty cells carry no prior mass; their continuation value is set to zero. -/
def stop (s : Cell) : ℝ := 1 / (s.card : ℝ)

/-- Probability of a true response under the uniform posterior. -/
def weight (s : Cell) (i : Fin 3) : unitInterval :=
  ⟨((next s i true).card : ℝ) / (s.card : ℝ), by
    constructor
    · positivity
    · by_cases h : s.card = 0
      · simp [h]
      · have hp : 0 < (s.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
        apply (div_le_iff₀ hp).2
        rw [one_mul]
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)⟩

/-- Actual conditional response distribution, with false chosen on the unreachable empty cell. -/
def law (s : Cell) (i : Fin 3) : FinDist Bool :=
  FinDist.mixture (weight s i) (FinDist.pure true) (FinDist.pure false)

theorem law_expect (s : Cell) (i : Fin 3) (f : Bool → ℝ) :
    (law s i).expect f =
      (((next s i true).card : ℝ) / (s.card : ℝ)) * f true +
      (1 - ((next s i true).card : ℝ) / (s.card : ℝ)) * f false := by
  simp [law, FinDist.expect_mixture, FinDist.expect_pure, smul_eq_mul, weight]

theorem law_true (s : Cell) (i : Fin 3) :
    (law s i).pmf true = ((next s i true).card : ℝ) / (s.card : ℝ) := by
  simp [law, FinDist.mixture_pmf, FinDist.pure_pmf, weight]

theorem law_false (s : Cell) (i : Fin 3) :
    (law s i).pmf false = 1 - ((next s i true).card : ℝ) / (s.card : ℝ) := by
  simp [law, FinDist.mixture_pmf, FinDist.pure_pmf, weight]

/-- Every query remains available. Buying a repeat is permitted but unhelpful. -/
def menu (_ : Cell) : Finset (Fin 3) := Finset.univ

/-- This witness uses a hard cap of two tests, rather than positive fees. -/
def fee (_ : Cell) (_ : Fin 3) : ℝ := 0

local notation "P" => payoffs stop menu fee law next

theorem stop_le_one (s : Cell) : stop s ≤ 1 := by
  unfold stop
  by_cases h : s.card = 0
  · simp [h]
  · have hp : 0 < (s.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    apply (div_le_iff₀ hp).2
    rw [one_mul]
    exact_mod_cast Nat.pos_of_ne_zero h

/-- Success probability of guessing a particular state under the uniform cell posterior. -/
def guessSuccess (s : Cell) (x : Fin 4) : ℝ :=
  if x ∈ s then stop s else 0

theorem guess_success_le (s : Cell) (x : Fin 4) : guessSuccess s x ≤ stop s := by
  unfold guessSuccess
  split
  · exact le_rfl
  · unfold stop
    positivity

theorem guess_success_attained (s : Cell) (h : s.Nonempty) :
    ∃ x : Fin 4, guessSuccess s x = stop s := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, by simp [guessSuccess, hx]⟩

/-- No contingent plan can guess with conditional expected success above one. -/
theorem payoff_le_one (n : ℕ) (s : Cell) (v : ℝ) (hv : v ∈ P n s) : v ≤ 1 := by
  induction n generalizing s v with
  | zero =>
    have he : v = stop s := by simpa [payoffs] using hv
    rw [he]
    exact stop_le_one s
  | succ n ih =>
    change v = stop s ∨ ∃ i ∈ menu s, ∃ f : Bool → ℝ,
      (∀ r, f r ∈ P n (next s i r)) ∧ (law s i).expect f - fee s i = v at hv
    rcases hv with rfl | ⟨i, _, f, hf, rfl⟩
    · exact stop_le_one s
    · have hm := (law s i).expect_mono f (fun _ ↦ 1) (fun r ↦ ih _ _ (hf r))
      rw [FinDist.expect_const] at hm
      simpa [fee] using hm

private theorem one_after_index (r : Bool) :
    (1 : ℝ) ∈ P 1 (next root 0 r) := by
  cases r
  · right
    refine ⟨2, by simp [menu], fun t ↦ stop (next (next root 0 false) 2 t), ?_, ?_⟩
    · intro t
      simp [payoffs]
    · norm_num [law_expect, fee, stop, next, read, root]
  · right
    refine ⟨1, by simp [menu], fun t ↦ stop (next (next root 0 true) 1 t), ?_, ?_⟩
    · intro t
      simp [payoffs]
    · norm_num [law_expect, fee, stop, next, read, root]

/-- The two-query adaptive plan identifies all hidden states. Its optimality
is expressed directly in the native finite-horizon Bellman payoff set. -/
theorem adaptive_optimum : IsGreatest (P 2 root) 1 := by
  constructor
  · right
    refine ⟨0, by simp [menu], fun _ ↦ 1, one_after_index, ?_⟩
    simp [FinDist.expect_const, fee]
  · intro x hx
    exact payoff_le_one 2 root x hx

/-- Value of using two precommitted query identities, while still choosing the
optimal terminal guess from both answers. -/
def fixedPair (i j : Fin 3) : ℝ :=
  (law root i).expect (fun r ↦
    (law (next root i r) j).expect (fun t ↦ stop (next (next root i r) j t)))

/-- Value of using one precommitted query. -/
def fixedSingle (i : Fin 3) : ℝ :=
  (law root i).expect (fun r ↦ stop (next root i r))

/-- The best precommitted pair has success 3/4, including repeated queries. -/
theorem fixed_pair_le (i j : Fin 3) : fixedPair i j ≤ 3 / 4 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [fixedPair, law_expect, stop, next, read, root]

theorem fixed_pair_attained : fixedPair 0 1 = 3 / 4 := by
  norm_num [fixedPair, law_expect, stop, next, read, root]

/-- Fewer queries cannot avoid the gap. -/
theorem fixed_single_le (i : Fin 3) : fixedSingle i ≤ 1 / 2 := by
  fin_cases i <;> norm_num [fixedSingle, law_expect, stop, next, read, root]

theorem fixed_zero : stop root = 1 / 4 := by
  norm_num [stop, root]

/-- An optional early stop in a precommitted order cannot hurt, and may be
ignored because all further tests are free. -/
def fixedOptional (i j : Fin 3) : ℝ :=
  max (stop root) ((law root i).expect (fun r ↦
    max (stop (next root i r))
      ((law (next root i r) j).expect (fun t ↦ stop (next (next root i r) j t)))))

theorem fixed_optional_eq (i j : Fin 3) : fixedOptional i j = fixedPair i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [fixedOptional, fixedPair, law_expect, stop, next, read, root, max_def]

/-- The same exact Bayesian model has strict adaptive value above every
zero-, one-, or two-query fixed acquisition schedule. -/
theorem strict_adaptivity :
    IsGreatest (P 2 root) 1 ∧
    stop root < 1 ∧ (∀ i, fixedSingle i < 1) ∧
    (∀ i j, fixedOptional i j < 1) :=
  ⟨adaptive_optimum, by rw [fixed_zero]; norm_num,
    fun i ↦ (fixed_single_le i).trans_lt (by norm_num),
    fun i j ↦ by rw [fixed_optional_eq]; exact (fixed_pair_le i j).trans_lt (by norm_num)⟩

end MathEconLibExamples.BayesianAddress
