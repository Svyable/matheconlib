/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.DynamicProgramming.StateAggregation
public import MathEconLib.GameTheory.Strategic.Mixed.Minimax
import Mathlib.Tactic

/-!
# Exact bounded-span action pruning

For a deleted action, compare its score to the maximum score of a nonempty
retained menu. Over continuation tables of span at most L, its worst
advantage is attained and equals the minimum over mixtures of retained
actions of the reward difference plus β L times the total variation of
the two transition laws.

The minimax step uses the existing finite strategic-game saddle theorem.
The maximizing player's pure actions are Boolean masks of the states.
A mixed mask gives an actual continuation table by its mean, and the
positive-coordinate mask attains the total variation tariff. There is no
need to assume an arbitrary independent sampler for the state coordinates.

This is a classical convex minimax argument on the native finite MDP
interface; it does not claim novelty or approximate policy equivalence
without the stated span/discount premises.

Reference: the existing Arthur Freitas Ramos finite minimax module,
which transports Sion's theorem to FinDist strategic profiles.
-/

@[expose] public section

noncomputable section

open BigOperators MathEconLib.Probability MathEconLib.GameTheory NNReal

namespace MathEconLib.DynamicProgramming.StochasticBellman

universe u
variable {S A : Type u} [Fintype S]


/-- A continuation table has span at most L. -/
def BoundedSpan (v : S → ℝ) (L : ℝ) : Prop := ∀ x y, v x - v y ≤ L

/-- The continuation taking value L on a Boolean state mask and zero elsewhere. -/
def maskValue (L : ℝ) (w : S → Bool) : S → ℝ :=
  fun x => if w x then L else 0

private lemma tv_eq_sum_positive (p q : FinDist S) :
    tv p q = ∑ x, max (p.pmf x - q.pmf x) 0 := by
  have hzero : ∑ x, (p.pmf x - q.pmf x) = 0 := by
    rw [Finset.sum_sub_distrib, p.sum_one, q.sum_one, sub_self]
  have hpoint (x : S) :
      |p.pmf x - q.pmf x| + (p.pmf x - q.pmf x) =
        2 * max (p.pmf x - q.pmf x) 0 := by
    by_cases h : 0 ≤ p.pmf x - q.pmf x
    · rw [abs_of_nonneg h, max_eq_left h]; ring
    · have h' := le_of_not_ge h
      rw [abs_of_nonpos h', max_eq_right h']; ring
  have h : (∑ x, (|p.pmf x - q.pmf x| + (p.pmf x - q.pmf x))) =
      ∑ x, 2 * max (p.pmf x - q.pmf x) 0 := Finset.sum_congr rfl (fun x _ => hpoint x)
  rw [Finset.sum_add_distrib, hzero, add_zero, ← Finset.mul_sum] at h
  unfold tv
  linarith

/-- On a box, total variation bounds the one-sided difference of expectations. -/
theorem expect_sub_le_tv_box (p q : FinDist S) (L : ℝ) (v : S → ℝ)
    (hv : ∀ x, 0 ≤ v x ∧ v x ≤ L) :
    p.expect v - q.expect v ≤ L * tv p q := by
  rw [tv_eq_sum_positive, Finset.mul_sum]
  simp only [FinDist.expect_eq_sum, smul_eq_mul, ← Finset.sum_sub_distrib, ← sub_mul]
  apply Finset.sum_le_sum
  intro x _
  by_cases h : 0 ≤ p.pmf x - q.pmf x
  · rw [max_eq_left h, mul_comm L]
    exact mul_le_mul_of_nonneg_left (hv x).2 h
  · have h' := le_of_not_ge h
    rw [max_eq_right h', mul_zero]
    exact mul_nonpos_of_nonpos_of_nonneg h' (hv x).1

/-- The positive-coordinate mask attains the TV expectation bound exactly. -/
theorem expect_sub_eq_tv_mask (p q : FinDist S) (L : ℝ) :
    p.expect (maskValue L (fun x => decide (q.pmf x ≤ p.pmf x))) -
      q.expect (maskValue L (fun x => decide (q.pmf x ≤ p.pmf x))) = L * tv p q := by
  rw [tv_eq_sum_positive, Finset.mul_sum]
  simp only [FinDist.expect_eq_sum, smul_eq_mul, ← Finset.sum_sub_distrib, ← sub_mul]
  apply Finset.sum_congr rfl
  intro x _
  simp only [maskValue, decide_eq_true_eq]
  by_cases h : q.pmf x ≤ p.pmf x
  · rw [ite_eq_left h, max_eq_left (sub_nonneg.mpr h)]
    ring
  · rw [ite_eq_right h, max_eq_right (sub_nonpos.mpr (le_of_not_ge h)), mul_zero, mul_zero]

-- Both players can use the same product action type; their irrelevant coordinates
-- have no effect on payoffs. Lift pure marginals through a chosen default.
private def matrixGame {X Y : Type u} (f : X → Y → ℝ) :
    StrategicGame (Fin 2) (fun _ => X × Y) ℝ where
  payoff _ a := f (a 0).1 (a 1).2

private theorem matrix_expected {X Y : Type u} [Fintype X] [Fintype Y] (f : X → Y → ℝ)
    (σ : Fin 2 → FinDist (X × Y)) :
    (matrixGame f).finiteExpectedPayoff 0 σ =
      (σ 1).expect (fun y => (σ 0).expect (fun x => f x.1 y.2)) := by
  rw [StrategicGame.finiteExpectedPayoff_eq_sum]
  simp only [Fin.prod_univ_two, smul_eq_mul, matrixGame]
  calc
    _ = ∑ z : (X × Y) × (X × Y), σ 0 z.1 * σ 1 z.2 * f z.1.1 z.2.2 :=
      Fintype.sum_equiv (finTwoArrowEquiv (X × Y)) _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp only [FinDist.expect_eq_sum, smul_eq_mul, Finset.mul_sum, FinDist.pmf_eq_coe]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro x _
      ring

/-- The existing finite strategic-game minimax theorem applied to a rectangular payoff table. -/
private theorem matrix_saddle {X Y : Type u} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → ℝ) :
    ∃ μ : FinDist X, ∃ nu : FinDist Y,
      (∀ μ' : FinDist X,
        nu.expect (fun y => μ'.expect (fun x => f x y)) ≤
          nu.expect (fun y => μ.expect (fun x => f x y))) ∧
      (∀ nu' : FinDist Y,
        nu.expect (fun y => μ.expect (fun x => f x y)) ≤
          nu'.expect (fun y => μ.expect (fun x => f x y))) := by
  classical
  obtain ⟨σ, h₀, h₁⟩ := (matrixGame f).exists_saddlePoint_finiteExpectedPayoff
  let x₀ : X := Classical.choice inferInstance
  let y₀ : Y := Classical.choice inferInstance
  refine ⟨(σ 0).map Prod.fst, (σ 1).map Prod.snd, fun μ' => ?_, fun nu' => ?_⟩
  · have h := h₀ (μ'.map (fun x => (x, y₀)))
    rw [matrix_expected, matrix_expected] at h
    simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
      FinDist.expect_map, Function.comp_def] at h ⊢
    exact h
  · have h := h₁ (nu'.map (fun y => (x₀, y)))
    rw [matrix_expected, matrix_expected] at h
    simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
      FinDist.expect_map, Function.comp_def] at h ⊢
    exact h

private theorem expect_comm {X Y : Type u} [Fintype X] [Fintype Y]
    (p : FinDist X) (q : FinDist Y) (f : X → Y → ℝ) :
    p.expect (fun x => q.expect (f x)) = q.expect (fun y => p.expect (fun x => f x y)) := by
  simp only [FinDist.expect_eq_sum, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  ring

variable (M : Model S A) (β : ℝ≥0)

section MeanMask

variable [DecidableEq S]

private def meanMask (L : ℝ) (μ : FinDist (S → Bool)) : S → ℝ :=
  fun x => μ.expect (fun w => maskValue L w x)

private theorem meanMask_box (L : ℝ) (hL : 0 ≤ L) (μ : FinDist (S → Bool)) (x : S) :
    0 ≤ meanMask L μ x ∧ meanMask L μ x ≤ L := by
  unfold meanMask
  constructor
  · calc
      0 = μ.expect (fun _ => (0 : ℝ)) := (μ.expect_const 0).symm
      _ ≤ _ := μ.expect_mono _ _ (fun w => by unfold maskValue; split <;> simp [hL])
  · calc
      _ ≤ μ.expect (fun _ => L) :=
        μ.expect_mono _ _ (fun w => by unfold maskValue; split <;> simp [hL])
      _ = L := μ.expect_const L

private theorem score_meanMask (L : ℝ) (μ : FinDist (S → Bool)) (s : S) (a : A) :
    μ.expect (fun w => score M β (maskValue L w) s a) =
      score M β (meanMask L μ) s a := by
  change μ.expect (fun w => M.reward s a + (β : ℝ) • (M.row s a).expect (maskValue L w)) =
    M.reward s a + (β : ℝ) • (M.row s a).expect (meanMask L μ)
  rw [FinDist.expect_const_add]
  change M.reward s a + μ.expect ((β : ℝ) • (fun w => (M.row s a).expect (maskValue L w))) = _
  rw [FinDist.expect_smul, expect_comm]
  rfl

end MeanMask

variable (s : S) (a : A) (B : Finset A)

/-- Advantage of the deleted action over the best retained action at a continuation. -/
def deletionGap (hB : B.Nonempty) (v : S → ℝ) : ℝ :=
  score M β v s a - B.sup' hB (score M β v s)

private def averageGap (v : S → ℝ) (nu : FinDist ↥B) : ℝ :=
  nu.expect (fun b => gap M β v s a b.1)

/-- The reward difference plus the discounted span times the TV discrepancy
from a mixture of retained transition rows. -/
def deletionTariff (L : ℝ) (nu : FinDist ↥B) : ℝ :=
  M.reward s a - nu.expect (fun b => M.reward s b.1) +
    (β : ℝ) * L * tv (M.row s a) (nu.finMixture (fun b => M.row s b.1))

private theorem averageGap_eq (v : S → ℝ) (nu : FinDist ↥B) :
    averageGap M β s a B v nu =
      M.reward s a - nu.expect (fun b => M.reward s b.1) +
        (β : ℝ) * ((M.row s a).expect v - (nu.finMixture (fun b => M.row s b.1)).expect v) := by
  unfold averageGap gap
  rw [FinDist.expect_sub, FinDist.expect_const]
  have h : nu.expect (fun b => score M β v s b.1) =
      nu.expect (fun b => M.reward s b.1) +
        (β : ℝ) * (nu.finMixture (fun b => M.row s b.1)).expect v := by
    change nu.expect ((fun b => M.reward s b.1) +
      (β : ℝ) • (fun b => (M.row s b.1).expect v)) = _
    rw [FinDist.expect_add, FinDist.expect_smul, ← FinDist.expect_finMixture]
    rfl
  rw [h]
  unfold score
  ring

private theorem gap_le_average (hB : B.Nonempty) (v : S → ℝ) (nu : FinDist ↥B) :
    deletionGap M β s a B hB v ≤ averageGap M β s a B v nu := by
  unfold averageGap
  rw [← nu.expect_const (deletionGap M β s a B hB v)]
  apply nu.expect_mono
  intro b
  exact sub_le_sub_left (Finset.le_sup' (score M β v s) b.2) _

private theorem average_le_tariff_box (L : ℝ) (v : S → ℝ) (nu : FinDist ↥B)
    (hv : ∀ x, 0 ≤ v x ∧ v x ≤ L) :
    averageGap M β s a B v nu ≤ deletionTariff M β s a B L nu := by
  rw [averageGap_eq, deletionTariff]
  have h := expect_sub_le_tv_box (M.row s a) (nu.finMixture (fun b => M.row s b.1)) L v hv
  linarith [mul_le_mul_of_nonneg_left h β.coe_nonneg]

private theorem average_eq_tariff_mask (L : ℝ) (nu : FinDist ↥B) :
    averageGap M β s a B (maskValue L (fun x => decide
      ((nu.finMixture (fun b => M.row s b.1)).pmf x ≤ (M.row s a).pmf x))) nu =
      deletionTariff M β s a B L nu := by
  rw [averageGap_eq, expect_sub_eq_tv_mask, deletionTariff]
  ring

private theorem deletionGap_shift (hB : B.Nonempty) (v : S → ℝ) (c : ℝ) :
    deletionGap M β s a B hB (fun x => v x - c) = deletionGap M β s a B hB v := by
  have hs (b : A) :
      score M β (fun x => v x - c) s b = score M β v s b - (β : ℝ) * c := by
    unfold score
    rw [FinDist.expect_sub, FinDist.expect_const]
    ring
  unfold deletionGap
  rw [hs]
  obtain ⟨b, hb, hm⟩ := Finset.exists_max_image B (score M β v s) hB
  have h₀ : B.sup' hB (score M β v s) = score M β v s b :=
    le_antisymm (Finset.sup'_le _ _ hm) (Finset.le_sup' _ hb)
  have h₁ : B.sup' hB (score M β (fun x => v x - c) s) =
      score M β (fun x => v x - c) s b := by
    refine le_antisymm (Finset.sup'_le _ _ fun j hj => ?_) (Finset.le_sup' _ hb)
    rw [hs, hs]
    exact sub_le_sub_right (hm j hj) _
  rw [h₀, h₁, hs]
  ring

/-- Every retained mixture is a valid upper certificate on tables of bounded span. -/
theorem deletionGap_le_tariff (hB : B.Nonempty) (L : ℝ) (v : S → ℝ)
    (hv : BoundedSpan v L) (nu : FinDist ↥B) :
    deletionGap M β s a B hB v ≤ deletionTariff M β s a B L nu := by
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ v ⟨s, Finset.mem_univ s⟩
  let w : S → ℝ := fun x => v x - v i
  have hw (x : S) : 0 ≤ w x ∧ w x ≤ L :=
    ⟨sub_nonneg.mpr (hi x (Finset.mem_univ x)), hv x i⟩
  rw [← deletionGap_shift M β s a B hB v (v i)]
  exact (gap_le_average M β s a B hB w nu).trans
    (average_le_tariff_box M β s a B L w nu hw)

/-- The minimum mixture tariff and maximum bounded-span deletion gap coincide,
with witnesses attaining both extrema. The maximizing continuation lies in [0,L]. -/
theorem deletionTariff_attained (hB : B.Nonempty) (L : ℝ) (hL : 0 ≤ L) :
    ∃ nu : FinDist ↥B, ∃ v : S → ℝ,
      (∀ x, 0 ≤ v x ∧ v x ≤ L) ∧
      deletionGap M β s a B hB v = deletionTariff M β s a B L nu ∧
      (∀ w, BoundedSpan w L → deletionGap M β s a B hB w ≤ deletionGap M β s a B hB v) ∧
      ∀ nu', deletionTariff M β s a B L nu ≤ deletionTariff M β s a B L nu' := by
  classical
  have : Nonempty ↥B := by
    obtain ⟨b, hb⟩ := hB
    exact ⟨⟨b, hb⟩⟩
  obtain ⟨μ, nu, hmax, hmin⟩ := matrix_saddle
    (fun (w : S → Bool) (j : ↥B) => gap M β (maskValue L w) s a j.1)
  let v := meanMask L μ
  have hv : ∀ x, 0 ≤ v x ∧ v x ≤ L := meanMask_box L hL μ
  have hspan : BoundedSpan v L := fun x y => by linarith [(hv x).2, (hv y).1]
  have hgap (j : ↥B) :
      μ.expect (fun w => gap M β (maskValue L w) s a j.1) = gap M β v s a j.1 := by
    unfold gap
    rw [FinDist.expect_sub, score_meanMask, score_meanMask]
  have hmax' (w : S → Bool) :
      averageGap M β s a B (maskValue L w) nu ≤ averageGap M β s a B v nu := by
    have h := hmax (FinDist.pure w)
    simp_rw [FinDist.expect_pure, hgap] at h
    exact h
  have hmin' (j : ↥B) : averageGap M β s a B v nu ≤ gap M β v s a j.1 := by
    have h := hmin (FinDist.pure j)
    simp_rw [FinDist.expect_pure, hgap] at h
    exact h
  have he : averageGap M β s a B v nu = deletionTariff M β s a B L nu := by
    refine le_antisymm (average_le_tariff_box M β s a B L v nu hv) ?_
    rw [← average_eq_tariff_mask]
    exact hmax' _
  have hd : deletionGap M β s a B hB v = deletionTariff M β s a B L nu := by
    refine le_antisymm (deletionGap_le_tariff M β s a B hB L v hspan nu) ?_
    rw [← he]
    obtain ⟨j, hj, hm⟩ := Finset.exists_max_image B (score M β v s) hB
    have hh : B.sup' hB (score M β v s) = score M β v s j :=
      le_antisymm (Finset.sup'_le _ _ hm) (Finset.le_sup' _ hj)
    unfold deletionGap
    rw [hh]
    exact hmin' ⟨j, hj⟩
  exact ⟨nu, v, hv, hd, fun w hw => (deletionGap_le_tariff M β s a B hB L w hw nu).trans_eq hd.symm,
    fun nu' => by rw [← hd]; exact deletionGap_le_tariff M β s a B hB L v hspan nu'⟩

/-- Retain a nonempty sub-menu in every state, without changing rewards or rows. -/
def pruneMenus (M : Model S A) (retained : S → Finset A)
    (hn : ∀ s, (retained s).Nonempty) : Model S A where
  menu := retained
  available := hn
  reward := M.reward
  row := M.row

/-- A uniform tariff certificate for deleted actions at the retained optimal
value controls the discounted optimal-value error. The retained value must
satisfy the stipulated span bound. -/
theorem pruneMenus_value_error (M : Model S A) (β : ℝ≥0) (hβ : β < 1)
    (retained : S → Finset A) (hn : ∀ s, (retained s).Nonempty)
    (hsub : ∀ s, retained s ⊆ M.menu s) (L ε : ℝ) (hε : 0 ≤ ε)
    (hspan : BoundedSpan (valueFunction (pruneMenus M retained hn) β hβ) L)
    (hcert : ∀ s a, a ∈ M.menu s → a ∉ retained s →
      ∃ nu : FinDist ↥(retained s), deletionTariff M β s a (retained s) L nu ≤ ε) :
    ‖valueFunction (pruneMenus M retained hn) β hβ - valueFunction M β hβ‖ ≤
      ε / (1 - (β : ℝ)) := by
  let Q := pruneMenus M retained hn
  let w := valueFunction Q β hβ
  have hfix : bellman Q β w = w := fixed Q β hβ
  have hscore (s : S) (a : A) : score Q β w s a = score M β w s a := rfl
  have hlo (s : S) : w s ≤ bellman M β w s := by
    obtain ⟨b, hb, he⟩ := attained Q β w s
    rw [hfix, hscore] at he
    rw [he]
    exact score_le_bellman M β w s (hsub s hb)
  have hhi (s : S) : bellman M β w s - w s ≤ ε := by
    obtain ⟨a, ha, he⟩ := attained M β w s
    rw [he]
    by_cases hk : a ∈ retained s
    · have h := score_le_bellman Q β w s (a := a) hk
      rw [hscore, hfix] at h
      linarith
    · obtain ⟨nu, hnu⟩ := hcert s a ha hk
      have h := deletionGap_le_tariff M β s a (retained s) (hn s) L w hspan nu
      change score M β w s a - bellman Q β w s ≤ _ at h
      rw [hfix] at h
      exact h.trans hnu
  have hr : ‖w - bellman M β w‖ ≤ ε := by
    rw [pi_norm_le_iff_of_nonneg hε]
    intro s
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hlo s, hhi s]
  have hh : ‖w - valueFunction M β hβ‖ ≤ ‖w - bellman M β w‖ / (1 - (β : ℝ)) := by
    simpa only [dist_eq_norm, valueFunction] using (contracts M β hβ).dist_fixedPoint_le w
  exact hh.trans (div_le_div_of_nonneg_right hr (sub_nonneg.mpr (show (β : ℝ) ≤ 1 from hβ.le)))

end MathEconLib.DynamicProgramming.StochasticBellman
