/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Preferences.Profile
public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ordinal social choice under public signal refinement

The declared social objective is the number of agents ranking the selected
alternative at the top (all tied top alternatives receive a vote). This
objective uses only ordinal comparisons, not sums of interpersonal utility.
A report is observed before the decision. Deterministic refinement can
replicate coarse policies. Full revelation has zero value for a coarse
policy exactly when that policy attains the statewise maximal score on all
positive-probability states.

The worked plurality example also admits a profitable unilateral false
ranking. Optimal use of the reported profile does not establish truthful
reporting. This is not an Arrow impossibility theorem or a claim about
the optimality of plurality as a welfare criterion.
-/

@[expose] public noncomputable section
namespace MathEconLibExamples.OrdinalSignalChoice

open MathEconLib.Preferences MathEconLib.Probability

variable {I X S R C : Type*} [Fintype I] [Fintype S]

/-- Give each agent one approval for each alternative tied for top rank. -/
def topScore (P : Profile I (fun _ => X)) (x : X) : ℝ := by
  classical
  exact ∑ i, if ∀ y : X, (P i).le y x then 1 else 0

/-- Expected top-rank approvals under a deterministic public report. -/
def signalValue (d : FinDist S) (P : S → Profile I (fun _ => X))
    (r : S → R) (p : R → X) : ℝ :=
  d.expect (fun s => topScore (P s) (p (r s)))

/-- A deterministic refinement can imitate every coarser policy. -/
theorem refinement_lift (d : FinDist S) (P : S → Profile I (fun _ => X))
    (r : S → R) (g : R → C) (p : C → X) :
    signalValue d P (g ∘ r) p = signalValue d P r (p ∘ g) := rfl

theorem refined_optimum_dominates (d : FinDist S) (P : S → Profile I (fun _ => X))
    (r : S → R) (g : R → C) (p : C → X) (q : R → X)
    (hq : ∀ v : R → X, signalValue d P r v ≤ signalValue d P r q) :
    signalValue d P (g ∘ r) p ≤ signalValue d P r q := by
  rw [refinement_lift]
  exact hq (p ∘ g)

/-- With complete revelation, a statewise maximizer attains at least every
coarse policy's declared score. -/
theorem full_information_bound (d : FinDist S) (P : S → Profile I (fun _ => X))
    (r : S → R) (p : R → X) (q : S → X)
    (hq : ∀ s x, topScore (P s) x ≤ topScore (P s) (q s)) :
    signalValue d P r p ≤ signalValue d P id q :=
  d.expect_mono _ _ (fun s => hq s (p (r s)))

/-- The exact zero-value condition ignores only states of probability zero. -/
theorem full_information_eq_iff (d : FinDist S) (P : S → Profile I (fun _ => X))
    (r : S → R) (p : R → X) (q : S → X)
    (hq : ∀ s x, topScore (P s) x ≤ topScore (P s) (q s)) :
    signalValue d P r p = signalValue d P id q ↔
      ∀ s ∈ d.support, topScore (P s) (p (r s)) = topScore (P s) (q s) := by
  unfold signalValue
  rw [d.expect_eq_sum_support, d.expect_eq_sum_support]
  simp only [smul_eq_mul, id_eq]
  have hle (s : S) (_ : s ∈ d.support) :=
    mul_le_mul_of_nonneg_left (hq s (p (r s))) (d.nonneg s)
  constructor
  · intro h s hs
    have he := (Finset.sum_eq_sum_iff_of_le hle).mp h s hs
    have hp : 0 < d.pmf s := by
      simpa [FinDist.support] using hs
    exact mul_left_cancel₀ hp.ne' he
  · intro h
    exact Finset.sum_congr rfl (fun s hs => congrArg (fun z : ℝ => d.pmf s * z) (h s hs))

end MathEconLibExamples.OrdinalSignalChoice

namespace MathEconLibExamples.OrdinalSignalChoice.Example

open MathEconLib.Preferences MathEconLib.Probability

/-! Three alternatives indexed A=0, B=1, C=2. The natural-number ranks below
encode only order and never enter the social objective as cardinal utility. -/

def rank (s : Bool) (i : Fin 5) (a : Fin 3) : ℕ :=
  if s = true ∨ i = 0 then a.val
  else if i = 1 ∨ i = 2 then
    if a = 1 then 2 else if a = 0 then 1 else 0
  else 2 - a.val

def profile (s : Bool) : Profile (Fin 5) (fun _ => Fin 3) :=
  Profile.ofUtility (rank s)

theorem scores_false (a : Fin 3) :
    topScore (profile false) a = if a = 2 then 1 else 2 := by
  classical
  fin_cases a <;>
    norm_num [topScore, profile, Profile.ofUtility, CompletePreference.ofUtility,
      Preference.ofUtility, rank, Fin.sum_univ_succ, Fin.forall_fin_succ]

theorem scores_true (a : Fin 3) :
    topScore (profile true) a = if a = 2 then 5 else 0 := by
  classical
  fin_cases a <;>
    norm_num [topScore, profile, Profile.ofUtility, CompletePreference.ofUtility,
      Preference.ofUtility, rank, Fin.sum_univ_succ, Fin.forall_fin_succ]

private theorem uniform_bool_expect (f : Bool → ℝ) :
    (FinDist.uniform (α := Bool)).expect f = (f false + f true) / 2 := by
  rw [FinDist.expect_eq_sum]
  simp [FinDist.uniform_pmf, smul_eq_mul, Fintype.sum_bool]; ring

def revealedChoice (s : Bool) : Fin 3 := if s then 2 else 0

theorem revealed_optimal (s : Bool) (a : Fin 3) :
    topScore (profile s) a ≤ topScore (profile s) (revealedChoice s) := by
  cases s <;> fin_cases a <;>
    norm_num [revealedChoice, scores_false, scores_true]

/-- A fixed action without information can attain at most 3, with C unique. -/
theorem no_signal_value (a : Fin 3) :
    signalValue (FinDist.uniform (α := Bool)) profile (fun _ => ()) (fun _ => a) =
      if a = 2 then 3 else 1 := by
  rw [signalValue, uniform_bool_expect, scores_false, scores_true]
  fin_cases a <;> norm_num

theorem coarse_optimum :
    (∀ a : Fin 3,
      signalValue (FinDist.uniform (α := Bool)) profile (fun _ => ()) (fun _ => a) ≤ 3) ∧
    signalValue (FinDist.uniform (α := Bool)) profile (fun _ => ()) (fun _ => 2) = 3 := by
  constructor
  · intro a
    rw [no_signal_value]
    split <;> norm_num
  · rw [no_signal_value]
    norm_num

/-- The exact information gain is 1/2 approvals, and the optimal action
changes at false. -/
theorem revealed_value :
    signalValue (FinDist.uniform (α := Bool)) profile id revealedChoice = 7 / 2 := by
  rw [signalValue, uniform_bool_expect]
  norm_num [revealedChoice, scores_false, scores_true]

def reported : Profile (Fin 5) (fun _ => Fin 3) :=
  Function.update (profile false) 0 ((profile false) 1)

theorem reported_scores (a : Fin 3) :
    topScore reported a = if a = 1 then 3 else if a = 0 then 2 else 0 := by
  classical
  fin_cases a <;>
    norm_num [topScore, reported, Function.update, profile, Profile.ofUtility,
      CompletePreference.ofUtility, Preference.ofUtility, rank,
      Fin.sum_univ_succ, Fin.forall_fin_succ]

/-- Every top-score maximizing rule that picks A at the truthful tie is
manipulable by agent 0: misreporting B as top forces B to win, and the
agent's fixed true ordering strictly prefers B over A. -/
theorem manipulation (choose : Profile (Fin 5) (fun _ => Fin 3) → Fin 3)
    (hmax : ∀ P a, topScore P a ≤ topScore P (choose P))
    (htie : choose (profile false) = 0) :
    ((profile false) 0).toPreference.lt (choose (profile false)) (choose reported) := by
  have h := hmax reported 1
  rw [reported_scores, reported_scores] at h
  have hb : choose reported = 1 := by
    by_contra hn
    simp [hn] at h
    split at h <;> norm_num at h
  rw [htie, hb]
  norm_num [profile, Profile.ofUtility, CompletePreference.ofUtility,
    Preference.ofUtility, Preference.lt, rank]

end MathEconLibExamples.OrdinalSignalChoice.Example
