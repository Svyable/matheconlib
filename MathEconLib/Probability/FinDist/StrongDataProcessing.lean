/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.Dobrushin
public import MathEconLib.Probability.FinDist.MutualInformation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strong data processing for garbling kernels

`logRegret_garble_le` and `mutualInfo_garble_le` say that garbling never raises
log regret (finite KL divergence) or mutual information. This file makes the loss
quantitative: a kernel whose rows share mass contracts both by a fixed factor
strictly below one, and total variation contracts by the Dobrushin coefficient,
which is the best possible factor for it.

## Main statements

* `tv_garble_le_dobrushin_mul`, `isLeast_tv_garble_dobrushin` (sharp):
  `TV(garble K μ, garble K ν) ≤ dobrushin K * TV(μ, ν)`, where `dobrushin K` is
  the largest total variation distance between two rows of `K`, and no smaller
  nonnegative constant works for all `μ ν`. This restates the finite-mixture
  result of `MathEconLib.Probability.FinDist.Dobrushin` for `garble`.
* `logRegret_garble_le_of_minorization` (strong data processing for log regret):
  if every row of `K` dominates a common nonnegative vector `c`
  (`IsMinorization K c`, Doeblin's condition), then
  `logRegret (garble K μ) (garble K ν) ≤ (1 - ∑ z, c z) * logRegret μ ν`
  under the usual support condition. The best choice of `c` is the column-wise
  minimum `doeblinFloor K`, which gives the coefficient `doeblinCoeff K`
  (`logRegret_garble_le_doeblinCoeff`).
* `mutualInfo_garble_le_of_minorization`, `mutualInfo_garble_le_doeblinCoeff`:
  the same factor for mutual information, at every prior, with no hypotheses.
* `dobrushin_le_doeblinCoeff`: the Dobrushin coefficient never exceeds the Doeblin
  coefficient, so the log-regret factor proved here is never better than the
  total-variation factor.

## Sharpness

* `logRegret_garble_erasure`: for the erasure channel `erasure ε`, which reveals
  the signal with probability `1 - ε` and otherwise outputs `none`,
  `logRegret (garble (erasure ε) μ) (garble (erasure ε) ν) = (1 - ε) * logRegret μ ν`
  for all `μ ν`, with no support hypothesis. Its rows share exactly mass `ε`
  (`isMinorization_erasure`, `sum_erasure_floor`), so the factor
  `1 - ∑ z, c z` is attained: `isLeast_logRegret_contraction_erasure` shows that
  `1 - ε` is the least valid factor whenever the signal set has two points. As a
  function of the shared mass alone, the factor cannot be improved.
* `isLeast_tv_garble_dobrushin`: the total-variation factor is exact for every
  kernel.

## The sharper log-regret factor

The sharper log-regret factor `dobrushin K` (Cohen, Kemperman and Zbăganu: the KL
contraction coefficient of a kernel is at most its Dobrushin coefficient) is proved
in `MathEconLib.Probability.FinDist.DobrushinLogRegret`, which needs the interval
integral and so is kept out of this file. `dobrushin K` can be much smaller than
`doeblinCoeff K`: a kernel on three signals whose rows are uniform on the other two
signals has `doeblinCoeff K = 1` but `dobrushin K = 1 / 2`.

## Labels

Classical. Total-variation contraction by the Dobrushin coefficient is Dobrushin
(1956); the minorization (Doeblin) contraction for KL is a two-step use of the
log-sum inequality; the erasure channel is the standard example where both
coefficients are attained (Polyanskiy and Wu 2017). No novelty is claimed. The
finite-mixture Dobrushin theorem is Sven Hardy Benson's, from the branch
`research/sharp-dobrushin-484`.

## References

* R. L. Dobrushin (1956), *Central limit theorem for nonstationary Markov chains
  I*, *Theory of Probability and Its Applications* **1**(1), 65–80.
* Joel E. Cohen, Johannes H. B. Kemperman, Gheorghe Zbăganu (1998),
  *Comparisons of Stochastic Matrices with Applications in Information Theory,
  Statistics, Economics and Population Sciences*, Birkhäuser.
* Yury Polyanskiy, Yihong Wu (2017), *Strong data-processing inequalities for
  channels and Bayesian networks*, in *Convexity and Concentration*, IMA Volumes
  in Mathematics and its Applications **161**, Springer, 211–249.
-/

@[expose] public section

open BigOperators

namespace MathEconLib.Probability.GarblingKernel

open MathEconLib.Probability.ScoreRegret

variable {Θ Y Z : Type*} [Fintype Θ] [Fintype Y] [Fintype Z]

/-- `c` is a common component of the rows of `K` (Doeblin's minorization condition):
it is nonnegative and every row dominates it. -/
def IsMinorization (K : Y → FinDist Z) (c : Z → ℝ) : Prop :=
  (∀ z, 0 ≤ c z) ∧ ∀ y z, c z ≤ K y z

/-- **Strong data processing for log regret (Doeblin form).** If every row of `K`
dominates the common vector `c`, garbling multiplies log regret by at most
`1 - ∑ z, c z`. The common mass `c` passes both laws through unchanged, so it
carries no information; the log-sum inequality then charges only the remaining
mass `1 - ∑ z, c z` of each row. -/
theorem logRegret_garble_le_of_minorization (K : Y → FinDist Z) {c : Z → ℝ}
    (hc : IsMinorization K c) (μ ν : FinDist Y) (hsupp : ∀ y, ν y = 0 → μ y = 0) :
    logRegret (garble K μ) (garble K ν) ≤ (1 - ∑ z, c z) * logRegret μ ν := by
  obtain ⟨hc0, hcK⟩ := hc
  set D : Y → Z → ℝ := fun y z => K y z - c z with hD
  have hD0 : ∀ y z, 0 ≤ D y z := fun y z => sub_nonneg.mpr (hcK y z)
  have hDsum : ∀ y, ∑ z, D y z = 1 - ∑ z, c z := by
    intro y
    simp only [hD, Finset.sum_sub_distrib, show (∑ z, K y z) = 1 from (K y).sum_one]
  have hsplit : ∀ (ρ : FinDist Y) z, garble K ρ z = c z + ∑ y, ρ y * D y z := by
    intro ρ z
    have h1 : ∑ y, ρ y = 1 := ρ.sum_one
    simp only [garble_apply, hD, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1]
    ring
  have hμD : ∀ y z, 0 ≤ μ y * D y z := fun y z => mul_nonneg (μ.nonneg y) (hD0 y z)
  have hνD : ∀ y z, 0 ≤ ν y * D y z := fun y z => mul_nonneg (ν.nonneg y) (hD0 y z)
  have hsuppD : ∀ y z, ν y * D y z = 0 → μ y * D y z = 0 := by
    intro y z h
    rcases mul_eq_zero.mp h with h | h
    · rw [hsupp y h, zero_mul]
    · rw [h, mul_zero]
  -- step 1: peel off the common component, pointwise
  have hpeel : ∀ z, garble K μ z * Real.log (garble K μ z / garble K ν z)
      ≤ (∑ y, μ y * D y z) * Real.log ((∑ y, μ y * D y z) / (∑ y, ν y * D y z)) := by
    intro z
    have h := logSum_le (ι := Fin 2) ![c z, ∑ y, μ y * D y z] ![c z, ∑ y, ν y * D y z]
      (by intro i; fin_cases i
          · exact hc0 z
          · exact Finset.sum_nonneg fun y _ => hμD y z)
      (by intro i; fin_cases i
          · exact hc0 z
          · exact Finset.sum_nonneg fun y _ => hνD y z)
      (by intro i hi; fin_cases i
          · exact hi
          · simp only [Fin.isValue, Fin.mk_one, Matrix.cons_val_one,
              Matrix.cons_val_fin_one] at hi ⊢
            have := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hνD y z)).mp hi
            exact Finset.sum_eq_zero fun y hy => hsuppD y z (this y hy))
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h
    have hcc : c z * Real.log (c z / c z) = 0 := by
      by_cases h0 : c z = 0
      · simp [h0]
      · simp [div_self h0]
    rw [hsplit μ z, hsplit ν z]
    linarith
  have hterm : ∀ y z, (μ y * D y z) * Real.log ((μ y * D y z) / (ν y * D y z))
      = D y z * (μ y * Real.log (μ y / ν y)) := by
    intro y z
    by_cases hK : D y z = 0
    · simp [hK]
    · by_cases hμ : μ y = 0
      · simp [hμ]
      · rw [mul_div_mul_right _ _ hK]
        ring
  calc logRegret (garble K μ) (garble K ν)
      = ∑ z, garble K μ z * Real.log (garble K μ z / garble K ν z) := rfl
    _ ≤ ∑ z, (∑ y, μ y * D y z)
          * Real.log ((∑ y, μ y * D y z) / (∑ y, ν y * D y z)) :=
        Finset.sum_le_sum fun z _ => hpeel z
    _ ≤ ∑ z, ∑ y, (μ y * D y z) * Real.log ((μ y * D y z) / (ν y * D y z)) :=
        Finset.sum_le_sum fun z _ =>
          logSum_le _ _ (fun y => hμD y z) (fun y => hνD y z) (fun y => hsuppD y z)
    _ = ∑ y, ∑ z, D y z * (μ y * Real.log (μ y / ν y)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => hterm y z
    _ = (1 - ∑ z, c z) * logRegret μ ν := by
        unfold logRegret
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← Finset.sum_mul, hDsum y]


/-- The largest common component of the rows of `K`: the column-wise minimum. -/
noncomputable def doeblinFloor [Nonempty Y] (K : Y → FinDist Z) (z : Z) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun y => K y z

/-- The Doeblin coefficient of `K`: one minus the mass common to all of its rows. -/
noncomputable def doeblinCoeff [Nonempty Y] (K : Y → FinDist Z) : ℝ :=
  1 - ∑ z, doeblinFloor K z

/-- The column-wise minimum of the rows is a common component. -/
theorem isMinorization_doeblinFloor [Nonempty Y] (K : Y → FinDist Z) :
    IsMinorization K (doeblinFloor K) :=
  ⟨fun z => Finset.le_inf' _ _ fun y _ => (K y).nonneg z,
    fun y _ => Finset.inf'_le _ (Finset.mem_univ y)⟩

/-- Every common component lies below the column-wise minimum. -/
theorem IsMinorization.le_doeblinFloor [Nonempty Y] {K : Y → FinDist Z} {c : Z → ℝ}
    (hc : IsMinorization K c) (z : Z) : c z ≤ doeblinFloor K z :=
  Finset.le_inf' _ _ fun y _ => hc.2 y z

/-- The column-wise minimum gives the best coefficient among all common components. -/
theorem doeblinCoeff_le_of_minorization [Nonempty Y] {K : Y → FinDist Z} {c : Z → ℝ}
    (hc : IsMinorization K c) : doeblinCoeff K ≤ 1 - ∑ z, c z := by
  unfold doeblinCoeff
  have := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => hc.le_doeblinFloor z
  linarith

/-- The Doeblin coefficient is nonnegative: the common mass is at most one row's mass. -/
theorem doeblinCoeff_nonneg [Nonempty Y] (K : Y → FinDist Z) : 0 ≤ doeblinCoeff K := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  unfold doeblinCoeff
  have h := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) =>
    (isMinorization_doeblinFloor K).2 y z
  have h1 : ∑ z, K y z = 1 := (K y).sum_one
  linarith

/-- The Doeblin coefficient is at most one. -/
theorem doeblinCoeff_le_one [Nonempty Y] (K : Y → FinDist Z) : doeblinCoeff K ≤ 1 := by
  unfold doeblinCoeff
  have := Finset.sum_nonneg fun z (_ : z ∈ Finset.univ) => (isMinorization_doeblinFloor K).1 z
  linarith

/-- Strong data processing for log regret with the Doeblin coefficient. -/
theorem logRegret_garble_le_doeblinCoeff [Nonempty Y] (K : Y → FinDist Z) (μ ν : FinDist Y)
    (hsupp : ∀ y, ν y = 0 → μ y = 0) :
    logRegret (garble K μ) (garble K ν) ≤ doeblinCoeff K * logRegret μ ν :=
  logRegret_garble_le_of_minorization K (isMinorization_doeblinFloor K) μ ν hsupp

/-- **Strong data processing for mutual information.** A kernel with common
component `c` keeps at most a `1 - ∑ z, c z` share of the mutual information, at
every prior, with no hypotheses. -/
theorem mutualInfo_garble_le_of_minorization (π : FinDist Θ) (P : Θ → FinDist Y)
    (K : Y → FinDist Z) {c : Z → ℝ} (hc : IsMinorization K c) :
    mutualInfo π (fun θ => garble K (P θ)) ≤ (1 - ∑ z, c z) * mutualInfo π P := by
  rw [mutualInfo_eq_sum, mutualInfo_eq_sum, signalMarginal_garble, Finset.mul_sum]
  refine Finset.sum_le_sum fun θ _ => ?_
  by_cases hπ : π θ = 0
  · simp [hπ]
  · calc π θ * logRegret (garble K (P θ)) (garble K (signalMarginal π P))
        ≤ π θ * ((1 - ∑ z, c z) * logRegret (P θ) (signalMarginal π P)) :=
          mul_le_mul_of_nonneg_left (logRegret_garble_le_of_minorization K hc _ _
            (signalMarginal_support hπ)) (π.nonneg θ)
      _ = (1 - ∑ z, c z) * (π θ * logRegret (P θ) (signalMarginal π P)) := by ring

/-- Strong data processing for mutual information with the Doeblin coefficient. -/
theorem mutualInfo_garble_le_doeblinCoeff [Nonempty Y] (π : FinDist Θ) (P : Θ → FinDist Y)
    (K : Y → FinDist Z) :
    mutualInfo π (fun θ => garble K (P θ)) ≤ doeblinCoeff K * mutualInfo π P :=
  mutualInfo_garble_le_of_minorization π P K (isMinorization_doeblinFloor K)

/-! ### Dobrushin -/

/-- The Dobrushin coefficient of `K`: the largest total variation distance between
two of its rows. -/
noncomputable def dobrushin [Nonempty Y] (K : Y → FinDist Z) : ℝ :=
  (Finset.univ : Finset (Y × Y)).sup' Finset.univ_nonempty fun p => tv (K p.1) (K p.2)

/-- Each pair of rows is within the Dobrushin coefficient. -/
theorem tv_le_dobrushin [Nonempty Y] (K : Y → FinDist Z) (y y' : Y) :
    tv (K y) (K y') ≤ dobrushin K :=
  Finset.le_sup' (fun p : Y × Y => tv (K p.1) (K p.2)) (Finset.mem_univ (y, y'))

/-- The Dobrushin coefficient is nonnegative. -/
theorem dobrushin_nonneg [Nonempty Y] (K : Y → FinDist Z) : 0 ≤ dobrushin K := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  exact (tv_nonneg _ _).trans (tv_le_dobrushin K y y)

/-- A bound `C` on the total variation distance between any two rows bounds the
total variation contraction of garbling by `C`. -/
theorem tv_garble_le_of_row_bound (K : Y → FinDist Z) {C : ℝ}
    (hK : ∀ y y', tv (K y) (K y') ≤ C) (μ ν : FinDist Y) :
    tv (garble K μ) (garble K ν) ≤ C * tv μ ν := by
  have h := FinDist.sum_abs_finMixture_sub_le_of_row_pair_bound μ ν K (C := C)
    (fun i j => by have := hK i j; unfold tv at this; simp only [FinDist.pmf_eq_coe]; linarith)
  unfold tv
  change (∑ z, |(FinDist.finMixture μ K).pmf z - (FinDist.finMixture ν K).pmf z|) / 2 ≤
    C * ((∑ y, |μ.pmf y - ν.pmf y|) / 2)
  linarith

/-- **Total variation contracts by the Dobrushin coefficient.** -/
theorem tv_garble_le_dobrushin_mul [Nonempty Y] (K : Y → FinDist Z) (μ ν : FinDist Y) :
    tv (garble K μ) (garble K ν) ≤ dobrushin K * tv μ ν :=
  tv_garble_le_of_row_bound K (tv_le_dobrushin K) μ ν

/-- **Sharpness.** The Dobrushin coefficient is the least nonnegative total
variation contraction factor of a garbling kernel: two point masses at the
farthest pair of rows attain it. -/
theorem isLeast_tv_garble_dobrushin [Nonempty Y] (K : Y → FinDist Z) :
    IsLeast {C : ℝ | 0 ≤ C ∧ ∀ μ ν : FinDist Y,
      tv (garble K μ) (garble K ν) ≤ C * tv μ ν} (dobrushin K) := by
  classical
  refine ⟨⟨dobrushin_nonneg K, tv_garble_le_dobrushin_mul K⟩, ?_⟩
  rintro C ⟨hC0, hC⟩
  refine Finset.sup'_le _ _ fun p _ => ?_
  have h := hC (FinDist.pure p.1) (FinDist.pure p.2)
  rw [show garble K (FinDist.pure p.1) = K p.1 from FinDist.finMixture_pure_left _ _,
    show garble K (FinDist.pure p.2) = K p.2 from FinDist.finMixture_pure_left _ _] at h
  exact h.trans (mul_le_of_le_one_right hC0 (tv_le_one _ _))

omit [Fintype Y] in
/-- Each pair of rows of a kernel with common component `c` is within
`1 - ∑ z, c z` in total variation. -/
theorem tv_le_of_minorization {K : Y → FinDist Z} {c : Z → ℝ} (hc : IsMinorization K c)
    (y y' : Y) : tv (K y) (K y') ≤ 1 - ∑ z, c z := by
  unfold tv
  have hpt : ∀ z, |K y z - K y' z| ≤ K y z + K y' z - 2 * c z := fun z =>
    abs_sub_le_iff.mpr ⟨by linarith [hc.2 y' z], by linarith [hc.2 y z]⟩
  have h := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => hpt z
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    show (∑ z, K y z) = 1 from (K y).sum_one, show (∑ z, K y' z) = 1 from (K y').sum_one] at h
  linarith

/-- The Dobrushin coefficient never exceeds the Doeblin coefficient. -/
theorem dobrushin_le_doeblinCoeff [Nonempty Y] (K : Y → FinDist Z) :
    dobrushin K ≤ doeblinCoeff K :=
  Finset.sup'_le _ _ fun p _ => tv_le_of_minorization (isMinorization_doeblinFloor K) p.1 p.2


/-! ### Erasure -/

section Erasure

variable [DecidableEq Y]

/-- The erasure channel on `Y`: it reveals the signal with probability `1 - ε` and
outputs `none` with probability `ε`. -/
noncomputable def erasure (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (y : Y) : FinDist (Option Y) :=
  ⟨fun o => o.elim ε fun y' => if y' = y then 1 - ε else 0,
    fun o => by
      cases o with
      | none => exact h0
      | some y' =>
        change 0 ≤ if y' = y then 1 - ε else 0
        split_ifs <;> linarith,
    by
      change ∑ o : Option Y, o.elim ε (fun y' => if y' = y then 1 - ε else 0) = 1
      rw [Fintype.sum_option]
      simp⟩

@[simp] theorem erasure_none (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (y : Y) :
    erasure ε h0 h1 y none = ε := rfl

@[simp] theorem erasure_some (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (y y' : Y) :
    erasure ε h0 h1 y (some y') = if y' = y then 1 - ε else 0 := rfl

/-- The erasure channel outputs `none` with probability `ε` whatever the input law. -/
theorem garble_erasure_none (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (μ : FinDist Y) :
    garble (erasure ε h0 h1) μ none = ε := by
  simp [← Finset.sum_mul]

/-- The erasure channel reveals each signal with probability `1 - ε`. -/
theorem garble_erasure_some (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (μ : FinDist Y) (y : Y) :
    garble (erasure ε h0 h1) μ (some y) = (1 - ε) * μ y := by
  simp [mul_comm]

/-- The rows of the erasure channel share mass `ε` at `none`. -/
theorem isMinorization_erasure (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    IsMinorization (erasure (Y := Y) ε h0 h1) (fun o => o.elim ε fun _ => 0) := by
  refine ⟨fun o => ?_, fun y o => ?_⟩
  · cases o <;> simp [h0]
  · cases o with
    | none => simp
    | some y' => simp only [Option.elim_some, erasure_some]; split_ifs <;> linarith

omit [DecidableEq Y] in
/-- The common component of the erasure channel has total mass `ε`. -/
theorem sum_erasure_floor (ε : ℝ) :
    ∑ o : Option Y, o.elim ε (fun _ => (0 : ℝ)) = ε := by
  simp [Fintype.sum_option]

/-- **Equality for the erasure channel.** Erasure with probability `ε` multiplies
log regret by exactly `1 - ε`, with no support hypothesis. -/
theorem logRegret_garble_erasure (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (μ ν : FinDist Y) :
    logRegret (garble (erasure ε h0 h1) μ) (garble (erasure ε h0 h1) ν)
      = (1 - ε) * logRegret μ ν := by
  unfold logRegret
  rw [Fintype.sum_option, garble_erasure_none, garble_erasure_none, Finset.mul_sum]
  have hnone : ε * Real.log (ε / ε) = 0 := by
    by_cases h : ε = 0
    · simp [h]
    · simp [div_self h]
  rw [hnone, zero_add]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [garble_erasure_some, garble_erasure_some]
  by_cases h : 1 - ε = 0
  · simp [h]
  · rw [mul_div_mul_left _ _ h]; ring

/-- A point mass has log regret `log |Y|` against the uniform law. -/
theorem logRegret_pure_uniform [Nonempty Y] (y : Y) :
    logRegret (FinDist.pure y) (FinDist.uniform (α := Y)) = Real.log (Fintype.card Y) := by
  unfold logRegret
  simp

/-- **Sharpness of the Doeblin factor.** For the erasure channel on a signal set
with at least two points, `1 - ε` is the least valid log-regret contraction
factor. Its rows share mass exactly `ε`, so the factor `1 - ∑ z, c z` of
`logRegret_garble_le_of_minorization` is attained. -/
theorem isLeast_logRegret_contraction_erasure [Nontrivial Y] (ε : ℝ) (h0 : 0 ≤ ε)
    (h1 : ε ≤ 1) :
    IsLeast {η : ℝ | ∀ μ ν : FinDist Y, (∀ y, ν y = 0 → μ y = 0) →
      logRegret (garble (erasure ε h0 h1) μ) (garble (erasure ε h0 h1) ν)
        ≤ η * logRegret μ ν} (1 - ε) := by
  refine ⟨fun μ ν _ => (logRegret_garble_erasure ε h0 h1 μ ν).le, fun η hη => ?_⟩
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  have hpos : 0 < logRegret (FinDist.pure y) (FinDist.uniform (α := Y)) := by
    rw [logRegret_pure_uniform]
    exact Real.log_pos (by exact_mod_cast Fintype.one_lt_card)
  have h := hη (FinDist.pure y) FinDist.uniform (fun y' hy' => by
    simp at hy')
  rw [logRegret_garble_erasure] at h
  exact le_of_mul_le_mul_right h hpos

end Erasure

end MathEconLib.Probability.GarblingKernel
