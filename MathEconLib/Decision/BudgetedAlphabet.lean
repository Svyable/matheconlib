/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Decision.LosslessAlphabet
import Mathlib.Tactic.Linarith

/-!
# Budgeted report alphabets for a fixed decision problem

Continue the common-action criterion of MathEconLib #999 and the
hitting-set formulation of a lossless alphabet. With a positive label budget,
the best stochastic report is attained by a deterministic report: choose a
menu of at most k actions, then send each fine report to a maximizing action
in that menu. The objective is a sum of row maxima of the native joint
payoffs. Its difference from full-information value is exact regret.

Subtracting a lower bound from each payoff row gives a normalized monotone
set objective with diminishing returns, defined even on the empty menu.
This is the standard maximum-coverage/submodular form, not a claim of
novelty or a generic greedy guarantee.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace MathEconLib.Decision.BudgetedAlphabet

open MathEconLib.Probability

variable {Θ Y A : Type*} [Fintype Θ] [Fintype Y] [Fintype A] [Nonempty A]

/-- The value of a nonempty menu when the fine report can choose any action
from this menu. Signed payoffs are permitted. -/
def menuValue (π : FinDist Θ) (P : Θ → FinDist Y) (u : A → Θ → ℝ)
    (S : Finset A) (hS : S.Nonempty) : ℝ :=
  ∑ y, S.sup' hS (signalPayoff π P u y)

/-- Total extension used only for maximizing over the finite collection of
nonempty feasible menus. Empty menus are excluded from that collection. -/
def menuScore (π : FinDist Θ) (P : Θ → FinDist Y) (u : A → Θ → ℝ)
    (S : Finset A) : ℝ :=
  if hS : S.Nonempty then menuValue π P u S hS else 0

omit [Fintype A] [Nonempty A] in
theorem menuScore_of_nonempty (π : FinDist Θ) (P : Θ → FinDist Y)
    (u : A → Θ → ℝ) (S : Finset A) (hS : S.Nonempty) :
    menuScore π P u S = menuValue π P u S hS := by
  simp [menuScore, hS]

/-- A randomized channel cannot exceed the menu value of the image of its
optimal decoder. In particular at most k output symbols require at most
k menu actions. -/
theorem garble_le_menu {Z : Type*} [Fintype Z] [Nonempty Z]
    (π : FinDist Θ) (P : Θ → FinDist Y) (u : A → Θ → ℝ)
    (M : Y → FinDist Z) :
    ∃ (S : Finset A) (hS : S.Nonempty), S.card ≤ Fintype.card Z ∧
      decisionValue π (fun θ ↦ FinDist.finMixture (P θ) M) u ≤ menuValue π P u S hS := by
  classical
  let Q := fun θ ↦ FinDist.finMixture (P θ) M
  obtain ⟨rule, hr⟩ := exists_rulePayoff_eq_decisionValue π Q u
  let S := Finset.univ.image rule
  have hm (z : Z) : rule z ∈ S := Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩
  have hS : S.Nonempty := by
    obtain ⟨z⟩ := (inferInstance : Nonempty Z)
    exact ⟨rule z, hm z⟩
  have hcard : S.card ≤ Fintype.card Z := by
    calc
      S.card ≤ (Finset.univ : Finset Z).card := Finset.card_image_le
      _ = Fintype.card Z := Finset.card_univ
  refine ⟨S, hS, hcard, ?_⟩
  change decisionValue π Q u ≤ _
  rw [← hr, rulePayoff_eq_sum]
  simp_rw [Q, signalPayoff_garble]
  calc
    _ = ∑ y, ∑ z, (M y).pmf z * signalPayoff π P u y (rule z) := Finset.sum_comm
    _ ≤ ∑ y, ∑ z, (M y).pmf z * S.sup' hS (signalPayoff π P u y) := by
      exact Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun z _ ↦
        mul_le_mul_of_nonneg_left (Finset.le_sup' _ (hm z)) ((M y).nonneg z)
    _ = menuValue π P u S hS := by
      simp_rw [menuValue, ← Finset.sum_mul, FinDist.sum_one, one_mul]

/-- Conversely a nonempty menu fits into k labels and a deterministic encoder
and decoder together attain precisely its value. The optimal coarse decision
can only do better than that selected decoder. -/
theorem menu_le_deterministic (π : FinDist Θ) (P : Θ → FinDist Y)
    (u : A → Θ → ℝ) (S : Finset A) (hS : S.Nonempty) {k : ℕ}
    (hcard : S.card ≤ k) :
    ∃ e : Y → Fin k, menuValue π P u S hS ≤
      decisionValue π (fun θ ↦ FinDist.finMixture (P θ)
        (fun y ↦ FinDist.pure (e y))) u := by
  classical
  have h (y : Y) := Finset.exists_mem_eq_sup' hS (signalPayoff π P u y)
  choose sel hmem hopt using h
  have hS' := hS
  obtain ⟨a₀, _⟩ := hS'
  let e (y : Y) : Fin k := Fin.castLE hcard (S.equivFin ⟨sel y, hmem y⟩)
  have same (y y' : Y) (he : e y = e y') : sel y = sel y' := by
    have hf : S.equivFin ⟨sel y, hmem y⟩ = S.equivFin ⟨sel y', hmem y'⟩ :=
      Fin.ext (congrArg (fun z : Fin k ↦ z.val) he)
    exact congrArg Subtype.val (S.equivFin.injective hf)
  let decode (z : Fin k) : A :=
    if hz : ∃ y, e y = z then sel (Classical.choose hz) else a₀
  have hd (y : Y) : decode (e y) = sel y := by
    have hz : ∃ y', e y' = e y := ⟨y, rfl⟩
    simp only [decode, dite_eq_left hz]
    exact same (Classical.choose hz) y (Classical.choose_spec hz)
  let M := fun y ↦ FinDist.pure (e y)
  let Q := fun θ ↦ FinDist.finMixture (P θ) M
  refine ⟨e, le_trans ?_ (rulePayoff_le_decisionValue π Q u decode)⟩
  change menuValue π P u S hS ≤ rulePayoff π Q u decode
  apply le_of_eq
  rw [rulePayoff_eq_sum, menuValue]
  simp_rw [Q, signalPayoff_garble]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_eq_single_of_mem (e y) (Finset.mem_univ _)]
  · change S.sup' hS (signalPayoff π P u y) =
      (FinDist.pure (e y)).pmf (e y) * signalPayoff π P u y (decode (e y))
    rw [FinDist.pure_pmf_self, one_mul, hd, hopt]
  · intro z _ hz
    change (FinDist.pure (e y)).pmf z * signalPayoff π P u y (decode z) = 0
    rw [FinDist.pure_pmf_of_ne (Ne.symm hz), zero_mul]

omit [Fintype A] in
/-- Every finite positive label budget admits a maximizing nonempty action menu. -/
theorem exists_best_menu [Finite A] (π : FinDist Θ) (P : Θ → FinDist Y)
    (u : A → Θ → ℝ) {k : ℕ} (hk : 0 < k) :
    ∃ (S : Finset A) (hS : S.Nonempty), S.card ≤ k ∧
      ∀ (T : Finset A) (hT : T.Nonempty), T.card ≤ k →
        menuValue π P u T hT ≤ menuValue π P u S hS := by
  classical
  let : Fintype A := Fintype.ofFinite A
  let C : Finset (Finset A) := Finset.univ.powerset.filter
    (fun S ↦ S.Nonempty ∧ S.card ≤ k)
  have memC (S : Finset A) : S ∈ C ↔ S.Nonempty ∧ S.card ≤ k := by
    simp [C]
  have hC : C.Nonempty := by
    obtain ⟨a⟩ := (inferInstance : Nonempty A)
    exact ⟨{a}, (memC _).mpr ⟨Finset.singleton_nonempty _, by
      simpa using (Nat.succ_le_of_lt hk)⟩⟩
  obtain ⟨S, hSm, hmax⟩ := Finset.exists_mem_eq_sup' hC (menuScore π P u)
  obtain ⟨hS, hcard⟩ := (memC S).mp hSm
  refine ⟨S, hS, hcard, fun T hT ht ↦ ?_⟩
  rw [← menuScore_of_nonempty π P u T hT, ← menuScore_of_nonempty π P u S hS, ← hmax]
  exact Finset.le_sup' _ ((memC T).mpr ⟨hT, ht⟩)

/-- Exact budgeted compression theorem: an optimal menu and an attaining
deterministic encoder exist. Their common value bounds every stochastic
encoder into the same alphabet. -/
theorem budgeted_alphabet_optimal (π : FinDist Θ) (P : Θ → FinDist Y)
    (u : A → Θ → ℝ) {k : ℕ} (hk : 0 < k) :
    ∃ (S : Finset A) (hS : S.Nonempty) (e : Y → Fin k),
      S.card ≤ k ∧
      (∀ (T : Finset A) (hT : T.Nonempty), T.card ≤ k →
        menuValue π P u T hT ≤ menuValue π P u S hS) ∧
      decisionValue π (fun θ ↦ FinDist.finMixture (P θ)
        (fun y ↦ FinDist.pure (e y))) u = menuValue π P u S hS ∧
      (∀ M : Y → FinDist (Fin k),
        decisionValue π (fun θ ↦ FinDist.finMixture (P θ) M) u ≤
          menuValue π P u S hS) := by
  let : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨S, hS, hc, hbest⟩ := exists_best_menu π P u hk
  obtain ⟨e, he⟩ := menu_le_deterministic π P u S hS hc
  have upper (M : Y → FinDist (Fin k)) :
      decisionValue π (fun θ ↦ FinDist.finMixture (P θ) M) u ≤
        menuValue π P u S hS := by
    obtain ⟨T, hT, hcard, hle⟩ := garble_le_menu π P u M
    exact hle.trans (hbest T hT (by simpa using hcard))
  exact ⟨S, hS, e, hc, hbest, le_antisymm (upper _) he, upper⟩

/-- The loss from a nonempty action menu is the sum of its fine-row regrets. -/
theorem full_sub_menu_eq_regret (π : FinDist Θ) (P : Θ → FinDist Y)
    (u : A → Θ → ℝ) (S : Finset A) (hS : S.Nonempty) :
    decisionValue π P u - menuValue π P u S hS =
      ∑ y, (Finset.univ.sup' Finset.univ_nonempty (signalPayoff π P u y) -
        S.sup' hS (signalPayoff π P u y)) := by
  rw [decisionValue, menuValue, Finset.sum_sub_distrib]

end MathEconLib.Decision.BudgetedAlphabet

namespace MathEconLib.Decision.BudgetedAlphabet

section DiminishingReturns

variable {Y A : Type*} [Fintype Y] [DecidableEq A]

/-- Add an always-available zero action to normalize an empty menu to zero. -/
def rowNormalized (w : A → ℝ) (S : Finset A) : ℝ :=
  (insert none (S.image some)).sup' (Finset.insert_nonempty _ _)
    (fun x : Option A ↦ x.elim 0 w)

/-- The exact update when another action is added, including an empty old menu. -/
theorem rowNormalized_insert (w : A → ℝ) (S : Finset A) (a : A) :
    rowNormalized w (insert a S) = max (w a) (rowNormalized w S) := by
  calc
    _ = (insert (some a) (insert none (S.image some))).sup'
        (Finset.insert_nonempty _ _) (fun x : Option A ↦ x.elim 0 w) := by
      simp only [rowNormalized, Finset.image_insert, Finset.insert_comm none (some a)]
    _ = _ := by
      rw [Finset.sup'_insert (Finset.insert_nonempty _ _)]
      rfl

theorem rowNormalized_empty (w : A → ℝ) :
    rowNormalized w ∅ = 0 := by
  simp [rowNormalized]

theorem rowNormalized_mono (w : A → ℝ) {S T : Finset A} (h : S ⊆ T) :
    rowNormalized w S ≤ rowNormalized w T := by
  unfold rowNormalized
  apply Finset.sup'_mono
  exact Finset.insert_subset_insert _ (Finset.image_subset_image h)

/-- The normalized set objective is a sum of row maxima. -/
def normalizedValue (w : Y → A → ℝ) (S : Finset A) : ℝ :=
  ∑ y, rowNormalized (w y) S

theorem normalizedValue_empty (w : Y → A → ℝ) :
    normalizedValue w ∅ = 0 := by
  simp [normalizedValue, rowNormalized_empty]

theorem normalizedValue_mono (w : Y → A → ℝ) {S T : Finset A} (h : S ⊆ T) :
    normalizedValue w S ≤ normalizedValue w T :=
  Finset.sum_le_sum fun y _ ↦ rowNormalized_mono (w y) h

/-- Exact diminishing returns for every menu pair, even if the lower menu is
empty. A new action's marginal value is the positive part of the excess
of its row score over the old row maximum. -/
theorem normalizedValue_diminishing (w : Y → A → ℝ) {S T : Finset A}
    (h : S ⊆ T) (a : A) :
    normalizedValue w (insert a T) - normalizedValue w T ≤
      normalizedValue w (insert a S) - normalizedValue w S := by
  simp only [normalizedValue, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro y _
  rw [rowNormalized_insert, rowNormalized_insert]
  have hST := rowNormalized_mono (w y) h
  by_cases hS : w y a ≤ rowNormalized (w y) S
  · simp only [max_eq_right hS, max_eq_right (hS.trans hST), sub_self, le_refl]
  · rw [max_eq_left (le_of_not_ge hS)]
    by_cases hT : w y a ≤ rowNormalized (w y) T
    · rw [max_eq_right hT]
      linarith
    · rw [max_eq_left (le_of_not_ge hT)]
      linarith

/-- When every row has nonnegative scores, the zero action does not alter a
nonempty menu's maximum. This connects the normalized objective to the
original decision problem after shifting each payoff row. -/
theorem rowNormalized_eq_sup' (w : A → ℝ) (hw : ∀ a, 0 ≤ w a)
    (S : Finset A) (hS : S.Nonempty) :
    rowNormalized w S = S.sup' hS w := by
  unfold rowNormalized
  apply le_antisymm
  · apply Finset.sup'_le
    intro x hx
    rcases Finset.mem_insert.mp hx with he | hmem
    · subst x
      obtain ⟨a, ha⟩ := hS
      exact (hw a).trans (Finset.le_sup' w ha)
    · obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hmem
      subst x
      exact Finset.le_sup' w ha
  · apply Finset.sup'_le
    intro a ha
    have hm : some a ∈ insert none (S.image some) :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
    exact Finset.le_sup' (fun x : Option A ↦ x.elim 0 w) hm

end DiminishingReturns

open MathEconLib.Probability

variable {Θ Y A : Type*} [Fintype Θ] [Fintype Y] [Fintype A] [Nonempty A]
    [DecidableEq A]

omit [Fintype A] [Nonempty A] in
/-- Shifting the signed joint payoffs by any row-wise lower bound produces
the normalized set objective and changes the menu value by a fixed constant. -/
theorem normalizedValue_shift (π : FinDist Θ) (P : Θ → FinDist Y)
    (u : A → Θ → ℝ) (b : Y → ℝ)
    (hb : ∀ y a, b y ≤ signalPayoff π P u y a)
    (S : Finset A) (hS : S.Nonempty) :
    normalizedValue (fun y a ↦ signalPayoff π P u y a - b y) S =
      menuValue π P u S hS - ∑ y, b y := by
  rw [menuValue, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro y _
  rw [rowNormalized_eq_sup' _ (fun a ↦ sub_nonneg.mpr (hb y a)) S hS]
  obtain ⟨a, ha, hmax⟩ := Finset.exists_mem_eq_sup' hS (signalPayoff π P u y)
  apply le_antisymm
  · exact Finset.sup'_le hS _ fun c hc ↦ sub_le_sub_right (Finset.le_sup' _ hc) _
  · rw [hmax]
    exact Finset.le_sup' (fun c : A ↦ signalPayoff π P u y c - b y) ha

/-- The finite row minimum is always an admissible shift, including signed payoffs. -/
theorem normalizedValue_min_shift (π : FinDist Θ) (P : Θ → FinDist Y)
    (u : A → Θ → ℝ) (S : Finset A) (hS : S.Nonempty) :
    normalizedValue (fun y a ↦ signalPayoff π P u y a -
      Finset.univ.inf' Finset.univ_nonempty (signalPayoff π P u y)) S =
      menuValue π P u S hS -
        ∑ y, Finset.univ.inf' Finset.univ_nonempty (signalPayoff π P u y) :=
  normalizedValue_shift π P u _ (fun _ _ ↦ Finset.inf'_le _ (Finset.mem_univ _)) S hS

/-! A small maximum-coverage counterexample: the action covering four states
is the unique first greedy choice, yet with two labels it covers only five.
The two other actions cover all six. Counts are exact finite cardinalities;
under a uniform revealed-state experiment with unit coverage payoffs these
are six times the native menu values. -/

def cover (a : Fin 3) : Finset (Fin 6) :=
  if a = 0 then {0, 1, 2, 3} else if a = 1 then {0, 1, 4} else {2, 3, 5}

/-- Kernel-decidable exact six-state witness to failure of greedy menu selection. -/
theorem greedy_coverage_failure :
    (cover 0).card = 4 ∧ (cover 1).card = 3 ∧ (cover 2).card = 3 ∧
    (cover 0 ∪ cover 1).card = 5 ∧ (cover 0 ∪ cover 2).card = 5 ∧
    (cover 1 ∪ cover 2).card = 6 := by decide

end MathEconLib.Decision.BudgetedAlphabet
