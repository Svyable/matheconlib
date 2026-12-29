/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLibExamples.Decision.Recovery.OrderedAcquisition
public import Mathlib.Tactic.NormNum

/-!
# A pilot study that has no standalone value

An equally likely high or low site has residual loss 3p or 1-p at
first-layer probability p. A full test eliminates this loss for 3/2.
A pilot costing c reveals the site. There are six reduced pure policies.
In particular the pilot can precede full testing at both sites or neither.
-/

@[expose] public section
open MathEconLib.Probability
namespace Recovery.Pilot

inductive Choice where
  | stop
  | full
  | pilot (high low : Bool)

/-- Each Boolean indicates whether the full test is purchased. -/
def Fixed : Choice → Prop
  | .pilot a b => a = b
  | _ => True

noncomputable def cost (c p : ℝ) : Choice → ℝ
  | .stop => 1/2 + p
  | .full => 3/2
  | .pilot h l => c + ((if h then 3/2 else 3*p) + (if l then 3/2 else 1-p))/2

noncomputable def prior (c : ℝ) := min 1 (1/2 + 2*c/3)
noncomputable def opt (c : ℝ) := 1/2 + prior c

/-- An uninformative purchase in isolation can still have positive option value. -/
theorem alone (c p : ℝ) : cost c p (.pilot false false) = c + cost c p .stop := by
  simp only [cost, Bool.false_eq_true, ite_false]
  ring

theorem fixed_lower {c : ℝ} (hc : 0 ≤ c) (d : Choice) (hd : Fixed d) :
    3/2 ≤ cost c 1 d := by
  cases d with
  | stop => norm_num [cost]
  | full => exact le_rfl
  | pilot h l =>
    change h = l at hd
    subst l
    cases h <;> norm_num [cost] <;> linarith

theorem prior_valid {c : ℝ} (hc : 0 ≤ c) : 1/2 ≤ prior c ∧ prior c ≤ 1 :=
  ⟨le_min (by norm_num) (by linarith), min_le_left _ _⟩

theorem adaptive_lower {c : ℝ} (hc : 0 ≤ c) (d : Choice) : opt c ≤ cost c (prior c) d := by
  obtain ⟨hl, hu⟩ := prior_valid hc
  have hm : prior c ≤ 1/2 + 2*c/3 := min_le_right _ _
  unfold opt
  cases d with
  | stop => exact le_rfl
  | full => change _ ≤ (3:ℝ)/2; linarith
  | pilot h l => cases h <;> cases l <;> norm_num [cost] <;> linarith

/-- The same ordered prior defeats every finite lottery, not just the two
strategies mixed by the planner. -/
theorem lottery_lower {K : Type} [Fintype K] {c : ℝ} (hc : 0 ≤ c)
    (q : FinDist K) (d : K → Choice) :
    opt c ≤ q.expect (fun i => cost c (prior c) (d i)) ∧
    ((∀ i, Fixed (d i)) → 3/2 ≤ q.expect (fun i => cost c 1 (d i))) :=
  ⟨OrderedDesign.lower _ _ _ (fun i => adaptive_lower hc (d i)), fun hd =>
    OrderedDesign.lower _ _ _ (fun i => fixed_lower hc (d i) (hd i))⟩

/-- Buy the pilot with probability 2/3 and then fully test high sites only.
Above the cutoff stop immediately. -/
noncomputable def rate (c : ℝ) := if c < 3/4 then (2:ℝ)/3 else 0

theorem optimal (c p : ℝ) (hp : p ≤ 1) :
    0 ≤ rate c ∧ rate c ≤ 1 ∧
    rate c * cost c p (.pilot true false) + (1 - rate c) * cost c p .stop ≤ opt c ∧
    cost c p .stop ≤ 3/2 := by
  by_cases h : c < 3/4
  · have he : prior c = 1/2 + 2*c/3 := min_eq_right (by linarith)
    refine ⟨by norm_num [rate, h], by norm_num [rate, h], ?_, ?_⟩
    · simp only [rate, ite_eq_left h, cost, opt, he, Bool.false_eq_true, ite_false, ite_true]
      exact le_of_eq (by ring)
    · rw [cost]
      linarith
  · have he : prior c = 1 := min_eq_left (by linarith)
    norm_num [rate, h, opt, he, cost]
    linarith

theorem stop_iff (c : ℝ) : opt c = 3/2 ↔ 3/4 ≤ c := by
  unfold opt prior
  rcases le_total 1 (1/2 + 2*c/3) with h | h
  · rw [min_eq_left h]
    constructor <;> intro <;> linarith
  · rw [min_eq_right h]
    constructor <;> intro <;> linarith

/-- Buying the pilot and testing high sites minimizes expected loss
at the fixed buyer's least favorable prior when the fee is 1/8. -/
theorem pointwise (d : Choice) :
    cost (1/8) 1 (.pilot true false) ≤ cost (1/8) 1 d := by
  cases d with
  | stop | full => norm_num [cost]
  | pilot h l => cases h <;> cases l <;> norm_num [cost]

/-- The worst fixed prior is 1. Its pointwise advantage exceeds the
robust advantage by exactly 5/24. -/
theorem example_gap :
    prior (1/8) = 7/12 ∧ opt (1/8) = 13/12 ∧ 3/2 - opt (1/8) = 5/12 ∧
    3/2 - cost (1/8) 1 (.pilot true false) = 5/8 ∧
    opt (1/8) - cost (1/8) 1 (.pilot true false) = 5/24 := by
  norm_num [opt, prior, cost, min_def]

end Recovery.Pilot
