/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.AdaptiveObservation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# The expected-payoff address survey

An independent uniform index bit selects one of two independent uniform
specialist bits. Predict the selected bit; correct prediction pays one.
Each report costs c and at most two distinct reports may be bought.

This is a stochastic expected-payoff client of AdaptiveObservation (#1848).
The address information pattern also appears in the minimax client
AdaptiveResearch (#1663); the latter's objective and price threshold are
different. No second sequential probability carrier is introduced. The
state is a tuple of observed bits, the query menu removes known bits, and
the native horizon counts acquisitions. A fixed bundle may optimize its
terminal prediction after all selected observations. The adaptive plan
may instead choose its second acquisition after seeing the first answer.

The rational counts below certify the actual uniform posterior cells
and the conditional fair-bit laws. There are no ambiguous conventions
for tied terminal predictions: either tied action attains the same value.
-/

@[expose] public section

namespace MathEconLibExamples.AddressSurvey

open MathEconLib.Probability MathEconLib.DynamicProgramming.AdaptiveObservation
open Finset BigOperators

/-- Index, left specialist and right specialist, respectively. -/
abbrev World := Bool × Bool × Bool

/-- None means unobserved; Some means the bit has been disclosed. -/
abbrev State := Option Bool × Option Bool × Option Bool

/-- Fixed acquisition flags in the same coordinate order. -/
abbrev Bundle := Bool × Bool × Bool

def empty : State := (none, none, none)

def target (u : World) : Bool := if u.1 then u.2.2 else u.2.1

def agrees (x : Option Bool) (y : Bool) : Bool :=
  match x with
  | none => true
  | some b => b == y

def compatible (s : State) : Finset World :=
  univ.filter fun u =>
    agrees s.1 u.1 && agrees s.2.1 u.2.1 && agrees s.2.2 u.2.2

def yesCount (s : State) : ℕ := ((compatible s).filter fun u => target u).card

def noCount (s : State) : ℕ := ((compatible s).filter fun u => !target u).card

/-- Uniform-cell probability of correct prediction with the better binary action. -/
def posteriorAccuracy (s : State) : ℚ :=
  (max (yesCount s) (noCount s) : ℚ) / ((compatible s).card : ℚ)

/-- Explicit optimal prediction table. -/
def accuracy (s : State) : ℚ :=
  match s.1 with
  | some false => if s.2.1.isSome then 1 else 1/2
  | some true => if s.2.2.isSome then 1 else 1/2
  | none =>
    match s.2.1, s.2.2 with
    | some x, some y => if x = y then 1 else 1/2
    | none, none => 1/2
    | _, _ => 3/4

/-- All 27 possible posterior states are nonempty and the counts agree. -/
theorem posterior_table : ∀ s : State,
    0 < (compatible s).card ∧ posteriorAccuracy s = accuracy s := by decide +kernel

/-- Native stopping payoff: optimal expected success probability. -/
noncomputable def stop (s : State) : ℝ := (accuracy s : ℝ)

/-- Query 0 reveals the index, 1 the left and 2 the right specialist. -/
def known (s : State) (q : Fin 3) : Option Bool :=
  if q = 0 then s.1 else if q = 1 then s.2.1 else s.2.2

def menu (s : State) : Finset (Fin 3) := ({0,1,2} : Finset (Fin 3)).filter fun q => known s q = none

def next (s : State) (q : Fin 3) (r : Bool) : State :=
  if q = 0 then (some r,s.2.1,s.2.2)
  else if q = 1 then (s.1,some r,s.2.2)
  else (s.1,s.2.1,some r)

def readBit (q : Fin 3) (u : World) : Bool :=
  if q = 0 then u.1 else if q = 1 then u.2.1 else u.2.2

/-- The updated state filters precisely the prior compatible cell. -/
theorem posterior_partition : ∀ (s : State) (q : Fin 3),
    q ∈ menu s → ∀ r : Bool,
      compatible (next s q r) =
        (compatible s).filter (fun u => readBit q u = r) := by decide +kernel

/-- For every feasible query, both response cells are exactly half of the
parent cell. Thus the uniform FinDist response is the actual conditional
law under the eight equally likely worlds, not a free assumption. -/
theorem posterior_halves : ∀ (s : State) (q : Fin 3),
    q ∈ menu s → ∀ r : Bool,
      2 * (compatible (next s q r)).card = (compatible s).card := by decide +kernel

/-- Each query removes exactly that coordinate, without reopening old reports. -/
theorem menu_erases : ∀ (s : State) (q : Fin 3),
    q ∈ menu s → ∀ r : Bool, menu (next s q r) = (menu s).erase q := by decide +kernel

noncomputable def response (_ : State) (_ : Fin 3) : FinDist Bool := FinDist.uniform

def fee (c : ℝ) (_ : State) (_ : Fin 3) : ℝ := c

/-- Native attainable survey payoffs under the uniform conditional responses. -/
noncomputable abbrev surveyPayoffs (c : ℝ) := payoffs stop menu (fee c) response next

private theorem initial_stop : stop empty = 1/2 := by
  norm_num [stop, accuracy, empty]

private theorem base_greatest (c : ℝ) (s : State) : IsGreatest (surveyPayoffs c 0 s) (stop s) := by
  simp [payoffs, IsGreatest, upperBounds]

/-- Index alone gives no immediate gain, while one specialist raises expected
accuracy from one half to three quarters. -/
theorem first_gross (q : Fin 3) :
    (response empty q).expect (stop ∘ next empty q) =
      if q = 0 then 1/2 else 3/4 := by
  fin_cases q <;>
    norm_num [response, next, empty, stop, accuracy, Function.comp_def,
      FinDist.expect_eq_sum, FinDist.uniform_pmf, Fintype.sum_bool]

/-- The single-query stopping decision is an exact native Bellman cutoff.
At the boundary a specialist ties stopping. -/
theorem one_query_stop_iff (c : ℝ) :
    IsGreatest (surveyPayoffs c 1 empty) (stop empty) ↔ 1/4 ≤ c := by
  rw [stop_iff stop menu (fee c) response next (base_greatest c)]
  constructor
  · intro h
    have he := h 1 (by decide)
    rw [first_gross, initial_stop] at he
    norm_num [fee] at he
    linarith
  · intro h q _
    rw [first_gross, initial_stop]
    fin_cases q <;> norm_num [fee] <;> linarith

/-- A native attained *feasible* two-stage plan: buy index, then only the
relevant specialist. It learns the target exactly and pays twice, not
three times. No optimality of this plan is assumed here. -/
theorem adaptive_attains (c : ℝ) : 1 - 2*c ∈ surveyPayoffs c 2 empty := by
  refine Or.inr ⟨0, by decide, fun _ => 1-c, ?_, ?_⟩
  · intro r
    refine Or.inr ⟨if r then 2 else 1, ?_, fun _ => 1, ?_, ?_⟩
    · cases r <;> decide
    · intro t
      cases r <;> cases t <;> norm_num [payoffs, stop, accuracy, next, empty]
    · simp [FinDist.expect_const, fee]
  · rw [FinDist.expect_const]
    unfold fee
    ring

/-- Fixed bundle with one flag per possible acquisition. -/
def size (B : Bundle) : ℕ :=
  (if B.1 then 1 else 0) + (if B.2.1 then 1 else 0) + (if B.2.2 then 1 else 0)

def observe (B : Bundle) (u : World) : State :=
  (if B.1 then some u.1 else none,
    if B.2.1 then some u.2.1 else none,
    if B.2.2 then some u.2.2 else none)

/-- Gross value under the actual uniform prior, with terminal decisions
optimized using the same stop table as the adaptive plan. -/
noncomputable def fixedGross (B : Bundle) : ℝ :=
  (FinDist.uniform (α := World)).expect fun u => stop (observe B u)

noncomputable def fixedGain (c : ℝ) (B : Bundle) : ℝ :=
  fixedGross B - c * (size B : ℝ) - 1/2

/-- Exhaust all eight acquisition flag vectors. The all-three bundle is
excluded by the two-report budget. -/
theorem fixed_gross_eq (B : Bundle) (h : size B ≤ 2) :
    fixedGross B = if B.2.1 || B.2.2 then 3/4 else 1/2 := by
  rcases B with ⟨i,l,r⟩
  cases i <;> cases l <;> cases r <;>
    norm_num [size] at h
  all_goals
    norm_num [fixedGross, observe, stop, accuracy, FinDist.expect_eq_sum,
      FinDist.uniform_pmf, Fintype.card_prod, Fintype.sum_prod_type, Fintype.sum_bool]

/-- Exact fixed-portfolio net gain above the no-information baseline. -/
theorem fixed_gain_le (c : ℝ) (hc : 0 ≤ c) (B : Bundle) (h : size B ≤ 2) :
    fixedGain c B ≤ max 0 (1/4-c) := by
  unfold fixedGain
  rw [fixed_gross_eq B h]
  rcases B with ⟨i,l,r⟩
  cases i <;> cases l <;> cases r <;> norm_num [size] at h
  all_goals
    norm_num [size] <;>
      linarith [le_max_left (0 : ℝ) (1/4-c), le_max_right (0 : ℝ) (1/4-c)]

def fixedResults (c : ℝ) : Set ℝ := {g | ∃ B : Bundle, size B ≤ 2 ∧ fixedGain c B = g}

/-- Both branches of the fixed optimum are attained: no acquisition or one
specialist. Any two-query fixed bundle pays more without improving its
gross value over a single specialist. -/
theorem fixed_best (c : ℝ) (hc : 0 ≤ c) :
    IsGreatest (fixedResults c) (max 0 (1/4-c)) := by
  have h0 : (0 : ℝ) ∈ fixedResults c := by
    refine ⟨(false,false,false), by decide, ?_⟩
    unfold fixedGain
    rw [fixed_gross_eq (false,false,false) (by decide)]
    norm_num [size]
  have h1 : 1/4-c ∈ fixedResults c := by
    refine ⟨(false,true,false), by decide, ?_⟩
    unfold fixedGain
    rw [fixed_gross_eq (false,true,false) (by decide)]
    norm_num [size] <;> ring
  refine ⟨?_, ?_⟩
  · by_cases h : 0 ≤ 1/4-c
    · rw [max_eq_right h]
      exact h1
    · rw [max_eq_left (le_of_lt (lt_of_not_ge h))]
      exact h0
  · rintro g ⟨B,hB,rfl⟩
    exact fixed_gain_le c hc B hB

/-- At any positive price below one quarter the contingent plan strictly
beats every fixed portfolio under the same two-query pathwise budget. -/
theorem strict_adaptive (c : ℝ) (hc : 0 < c) (h : c < 1/4) :
    ∃ v ∈ surveyPayoffs c 2 empty, ∀ g ∈ fixedResults c, 1/2+g < v := by
  refine ⟨1-2*c, adaptive_attains c, ?_⟩
  intro g hg
  have hb := (fixed_best c hc.le).2 hg
  rw [max_eq_right (by linarith : 0 ≤ 1/4-c)] at hb
  linarith

end MathEconLibExamples.AddressSurvey
