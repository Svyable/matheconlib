/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Score regret certifies posterior recovery: the general interface

`BinaryRecovery` proves the binary Brier instance: garbling that costs `Δ` in optimal Brier
reward moves the law by at most `√(Δ / 2)` in total variation. This file isolates the general
mechanism behind that bound and prices it for the two standard scores on a finite alphabet.

The interface is one inequality. If a score regret `Δ` between a true law `μ` and a recovered
law `ν` satisfies `c * TV(μ, ν) ^ 2 ≤ Δ` for some `c > 0`, then `TV(μ, ν) ≤ √(Δ / c)`
(`tv_le_sqrt_of_regret`), so every payoff problem with payoffs in `[0, 1]` at that prior loses
at most `√(Δ / c)` (`abs_expect_sub_le_sqrt_of_regret`). Composing with
`ReplaySimulation.abs_sub_le_of_rowTV_le` turns a per-state regret bound into a discounted
value bound; see `DynamicProgramming/ReplayScoreRegret.lean`.

## The two scores

* **Brier** (`brierRegret`, the two-coordinate normalization `∑ a, (μ a - ν a) ^ 2`, matching
  `BinaryRecovery`: on `Bool` it is `2 (p - q) ^ 2`). Cauchy–Schwarz gives
  `4 * TV ^ 2 ≤ d * brierRegret` on an alphabet of size `d`
  (`four_mul_tv_sq_le_card_mul_brierRegret`), i.e. the interface constant is `c = 4 / d` and
  `TV ≤ √(d * Δ / 4)`. The constant worsens linearly in the alphabet size, and this is not an
  artifact: for even `d = 2m` the two half-uniform laws attain equality
  (`halfLaw_tv`, `halfLaw_brierRegret`), so no dimension-free Brier constant exists
  (`not_exists_dimension_free_brier_constant`). On `Bool`, `c = 4 / 2 = 2`, recovering the
  binary `√(Δ / 2)`.
* **Log score** (`logRegret`, `∑ a, μ a * log (μ a / ν a)`). Pinsker's inequality
  `2 * TV ^ 2 ≤ logRegret` gives the dimension-free constant `c = 2`, hence
  `TV ≤ √(Δ / 2)` with no dependence on `d` (`tv_le_sqrt_logRegret_div_two`).
  Mathlib has measure-theoretic `klDiv` and its data-processing inequality but no
  Pinsker inequality, so it is proved here for finite alphabets
  (`two_mul_tv_sq_le_logRegret`, discharging the hypothesis-shaped `PinskerBound`):
  the binary case `2 * (p - q) ^ 2 ≤ p * log (p / q) + (1 - p) * log ((1 - p) / (1 - q))`
  (`binaryPinsker`, by the mean value theorem and the Padé bound
  `log (1 + x) ≥ 2x / (2 + x)`), then grouping outcomes by the sign of `μ a - ν a`
  (log-sum inequality). The support hypothesis is necessary with this definition:
  Lean's `Real.log 0 = 0` makes `logRegret (pure true) (pure false) = 0` while the
  total variation is `1`, so the unrestricted statement is false, not merely unproved
  (`logRegret_pure_true_pure_false`).

## Labels

Everything here is classical: Blackwell garbling, proper scoring rules, Cauchy–Schwarz, and
Pinsker. No novelty is claimed; the contribution is the exact interface, the sharp Brier
dimension cost, and a finite Pinsker proof, in a form the replay bound can consume.

## References

* David Blackwell (1953), *Equivalent Comparisons of Experiments*, *Annals of Mathematical
  Statistics* **24**(2), 265–272. [DOI](https://doi.org/10.1214/aoms/1177729032).
* Glenn W. Brier (1950), *Verification of Forecasts Expressed in Terms of Probability*,
  *Monthly Weather Review* **78**(1), 1–3.
  [DOI](https://doi.org/10.1175/1520-0493(1950)078%3C0001:VOFEIT%3E2.0.CO;2).
* Mark S. Pinsker (1964), *Information and Information Stability of Random Variables and
  Processes*. The inequality `KL ≥ 2 TV ^ 2` is his; the finite case is proved below
  (`two_mul_tv_sq_le_logRegret`).
-/

@[expose] public section

open BigOperators

namespace MathEconLib.Probability.ScoreRegret

variable {α : Type*} [Fintype α]

/-- Total variation distance between two finite laws: half their `ℓ¹` distance. This is
`ReplaySimulation.rowTV`; the two are definitionally equal. -/
noncomputable def tv (μ ν : FinDist α) : ℝ :=
  (∑ a, |μ a - ν a|) / 2

theorem tv_nonneg (μ ν : FinDist α) : 0 ≤ tv μ ν :=
  div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

theorem tv_self (μ : FinDist α) : tv μ μ = 0 := by
  simp [tv]

theorem tv_le_one (μ ν : FinDist α) : tv μ ν ≤ 1 := by
  have h : (∑ a, |μ a - ν a|) ≤ ∑ a, (μ a + ν a) :=
    Finset.sum_le_sum fun a _ => by
      have hμ : 0 ≤ μ a := μ.nonneg a
      have hν : 0 ≤ ν a := ν.nonneg a
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hμ1 : (∑ a, μ a) = 1 := μ.sum_one
  have hν1 : (∑ a, ν a) = 1 := ν.sum_one
  rw [Finset.sum_add_distrib, hμ1, hν1] at h
  unfold tv
  linarith

/-- Every payoff in `[0, 1]` has expectations within total variation. This is the sense in
which a total-variation certificate covers every bounded payoff problem at the prior. -/
theorem abs_expect_sub_le_tv (μ ν : FinDist α) (u : α → ℝ)
    (hu₀ : ∀ a, 0 ≤ u a) (hu₁ : ∀ a, u a ≤ 1) :
    |(∑ a, μ a * u a) - ∑ a, ν a * u a| ≤ tv μ ν := by
  have hshift : (∑ a, μ a * u a) - ∑ a, ν a * u a
      = ∑ a, (μ a - ν a) * (u a - 1 / 2) := by
    rw [← Finset.sum_sub_distrib]
    have h0 : (∑ a, (μ a - ν a) * (1 / 2 : ℝ)) = 0 := by
      have hμ1 : (∑ a, μ a) = 1 := μ.sum_one
      have hν1 : (∑ a, ν a) = 1 := ν.sum_one
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hμ1, hν1]
      norm_num
    calc (∑ a, (μ a * u a - ν a * u a))
        = (∑ a, (μ a - ν a) * u a) := Finset.sum_congr rfl fun a _ => by ring
      _ = (∑ a, (μ a - ν a) * (u a - 1 / 2)) + ∑ a, (μ a - ν a) * (1 / 2 : ℝ) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun a _ => by ring
      _ = _ := by rw [h0, add_zero]
  rw [hshift]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold tv
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [abs_mul]
  have hu : |u a - 1 / 2| ≤ 1 / 2 :=
    abs_le.mpr ⟨by linarith [hu₀ a], by linarith [hu₁ a]⟩
  calc |μ a - ν a| * |u a - 1 / 2|
      ≤ |μ a - ν a| * (1 / 2) :=
        mul_le_mul_of_nonneg_left hu (abs_nonneg _)
    _ = |μ a - ν a| / 2 := by ring

section Interface

variable {μ ν : FinDist α} {c Δ : ℝ}

/-- **The score-regret interface.** If a regret `Δ` dominates `c * TV ^ 2` with `c > 0`, the
recovered law is within `√(Δ / c)` of the true law. The hypothesis `0 < c` is essential:
at `c = 0` the premise is vacuous for every pair of laws. -/
theorem tv_le_sqrt_of_regret (hc : 0 < c) (h : c * (tv μ ν) ^ 2 ≤ Δ) :
    tv μ ν ≤ Real.sqrt (Δ / c) := by
  have h2 : (tv μ ν) ^ 2 ≤ Δ / c := by
    rw [le_div_iff₀ hc, mul_comm]
    exact h
  calc tv μ ν = Real.sqrt ((tv μ ν) ^ 2) := (Real.sqrt_sq (tv_nonneg μ ν)).symm
    _ ≤ Real.sqrt (Δ / c) := Real.sqrt_le_sqrt h2

/-- Garbling loss certifies recovery for every bounded payoff problem at the prior: under
the interface hypothesis, every payoff in `[0, 1]` loses at most `√(Δ / c)`. -/
theorem abs_expect_sub_le_sqrt_of_regret (hc : 0 < c) (h : c * (tv μ ν) ^ 2 ≤ Δ)
    (u : α → ℝ) (hu₀ : ∀ a, 0 ≤ u a) (hu₁ : ∀ a, u a ≤ 1) :
    |(∑ a, μ a * u a) - ∑ a, ν a * u a| ≤ Real.sqrt (Δ / c) :=
  (abs_expect_sub_le_tv μ ν u hu₀ hu₁).trans (tv_le_sqrt_of_regret hc h)

/-- Boundary `Δ = 0`: zero regret at a positive constant forces exact recovery. -/
theorem tv_eq_zero_of_regret_le_zero (hc : 0 < c) (h : c * (tv μ ν) ^ 2 ≤ 0) :
    tv μ ν = 0 := by
  by_contra hne
  have hpos : 0 < tv μ ν := lt_of_le_of_ne (tv_nonneg μ ν) (Ne.symm hne)
  exact absurd h (not_le.mpr (mul_pos hc (pow_pos hpos 2)))

end Interface

section Brier

/-- Brier regret between two finite laws, in the two-coordinate normalization of
`BinaryRecovery`: the sum over all coordinates of the squared mass error. On `Bool`, with
bit probabilities `p` and `q`, this is `2 (p - q) ^ 2`. -/
noncomputable def brierRegret (μ ν : FinDist α) : ℝ :=
  ∑ a, (μ a - ν a) ^ 2

theorem brierRegret_nonneg (μ ν : FinDist α) : 0 ≤ brierRegret μ ν :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **Brier dimension cost.** On an alphabet of size `d`, `4 * TV ^ 2 ≤ d * brierRegret`:
the interface constant is `c = 4 / d`, worsening linearly as the alphabet grows. -/
theorem four_mul_tv_sq_le_card_mul_brierRegret (μ ν : FinDist α) :
    4 * (tv μ ν) ^ 2 ≤ (Fintype.card α : ℝ) * brierRegret μ ν := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun a => |μ a - ν a|) (f := fun _ => (1 : ℝ)) (g := fun a => (μ a - ν a) ^ 2)
    (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _)
    (fun a _ => le_of_eq (by rw [sq_abs, one_mul]))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  have htv : 4 * (tv μ ν) ^ 2 = (∑ a, |μ a - ν a|) ^ 2 := by
    unfold tv
    ring
  rw [htv]
  exact h.trans_eq (by unfold brierRegret; ring)

/-- Brier recovery with the dimension cost explicit: `TV ≤ √(d * Δ / 4)`. -/
theorem tv_le_sqrt_card_mul_brierRegret_div_four [Nonempty α] (μ ν : FinDist α) :
    tv μ ν ≤ Real.sqrt ((Fintype.card α : ℝ) * brierRegret μ ν / 4) := by
  have hd : (0 : ℝ) < Fintype.card α := by
    exact_mod_cast Fintype.card_pos
  have h := four_mul_tv_sq_le_card_mul_brierRegret μ ν
  have h2 : (tv μ ν) ^ 2 ≤ (Fintype.card α : ℝ) * brierRegret μ ν / 4 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
    linarith
  calc tv μ ν = Real.sqrt ((tv μ ν) ^ 2) := (Real.sqrt_sq (tv_nonneg μ ν)).symm
    _ ≤ _ := Real.sqrt_le_sqrt h2

/-- The Brier interface constant `c = 4 / d`, in interface form. -/
theorem card_div_four_mul_tv_sq_le_brierRegret [Nonempty α] (μ ν : FinDist α) :
    (4 / (Fintype.card α : ℝ)) * (tv μ ν) ^ 2 ≤ brierRegret μ ν := by
  have hd : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have h := four_mul_tv_sq_le_card_mul_brierRegret μ ν
  rw [div_mul_eq_mul_div, div_le_iff₀ hd]
  linarith [h]

/-- Boundary `d = 1`: on a one-point alphabet every law is the same, so `TV = 0` and the
dimension cost is vacuous. -/
theorem tv_eq_zero_of_subsingleton [Subsingleton α] (μ ν : FinDist α) : tv μ ν = 0 := by
  have h : ∀ a, μ a = ν a := by
    intro a
    have hμ : μ a = 1 := by
      have h1 : (∑ b, μ b) = 1 := μ.sum_one
      rwa [Fintype.sum_subsingleton _ a] at h1
    have hν : ν a = 1 := by
      have h1 : (∑ b, ν b) = 1 := ν.sum_one
      rwa [Fintype.sum_subsingleton _ a] at h1
    rw [hμ, hν]
  simp [tv, h]

/-- Uniform law on one half of `Bool × Fin m`: mass `1 / m` on `(b, i)`, zero elsewhere.
The pair `halfLaw m hm true`, `halfLaw m hm false` is the Brier sharpness example. -/
noncomputable def halfLaw (m : ℕ) (hm : 0 < m) (b : Bool) : FinDist (Bool × Fin m) :=
  ⟨fun x => if x.1 = b then 1 / (m : ℝ) else 0, by
    constructor
    · intro x
      change 0 ≤ if x.1 = b then 1 / (m : ℝ) else 0
      split_ifs
      · positivity
      · exact le_rfl
    · rw [Fintype.sum_prod_type]
      have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
      cases b <;>
        simp [Finset.sum_const, Finset.card_univ, hm']⟩

@[simp] theorem halfLaw_apply (m : ℕ) (hm : 0 < m) (b : Bool) (x : Bool × Fin m) :
    halfLaw m hm b x = if x.1 = b then 1 / (m : ℝ) else 0 := rfl

theorem halfLaw_tv (m : ℕ) (hm : 0 < m) :
    tv (halfLaw m hm true) (halfLaw m hm false) = 1 := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hpos : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
  unfold tv
  rw [Fintype.sum_prod_type]
  simp only [halfLaw_apply, Fintype.sum_bool]
  simp [Finset.sum_const, Finset.card_univ]
  field_simp

theorem halfLaw_brierRegret (m : ℕ) (hm : 0 < m) :
    brierRegret (halfLaw m hm true) (halfLaw m hm false) = 2 / m := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold brierRegret
  rw [Fintype.sum_prod_type]
  simp only [halfLaw_apply, Fintype.sum_bool]
  simp [Finset.sum_const, Finset.card_univ]
  field_simp
  ring

/-- **Sharpness of the Brier dimension cost.** For every even alphabet size `d = 2m`, the
half-uniform pair attains `4 * TV ^ 2 = d * brierRegret` with `TV = 1` and regret `2 / m`.
For odd `d` equality in Cauchy–Schwarz would need all `|μ a - ν a|` equal and summing to
zero with balanced signs, which odd `d` forbids; the best odd-`d` constant is strictly
better and is not computed here. -/
theorem halfLaw_brier_sharp (m : ℕ) (hm : 0 < m) :
    4 * (tv (halfLaw m hm true) (halfLaw m hm false)) ^ 2
      = (Fintype.card (Bool × Fin m) : ℝ)
        * brierRegret (halfLaw m hm true) (halfLaw m hm false) := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [halfLaw_tv, halfLaw_brierRegret]
  simp [Fintype.card_prod]
  field_simp
  ring

/-- **Falsifier: no dimension-free Brier constant.** There is no `c > 0` with
`c * TV ^ 2 ≤ brierRegret` on every finite alphabet: the half-uniform pair on `Bool × Fin m`
has `TV = 1` and regret `2 / m`, below any fixed `c` for large `m`. This is the exact sense
in which Brier recovery pays for dimension and log score (Pinsker) does not. -/
theorem not_exists_dimension_free_brier_constant :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ (β : Type) [Fintype β] (μ ν : FinDist β),
      c * (tv μ ν) ^ 2 ≤ brierRegret μ ν := by
  rintro ⟨c, hc, h⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / c)
  have hmpos : 0 < m := by
    have h2c : (0 : ℝ) < 2 / c := by positivity
    exact_mod_cast lt_trans h2c hm
  have hle := h (Bool × Fin m) (halfLaw m hmpos true) (halfLaw m hmpos false)
  rw [halfLaw_tv, halfLaw_brierRegret] at hle
  have hm' : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hcm : c * m ≤ 2 := by
    have := mul_le_mul_of_nonneg_right hle hm'.le
    rw [div_mul_cancel₀ _ hm'.ne'] at this
    simpa using this
  have hcm' : 2 < c * m := by
    have := mul_lt_mul_of_pos_left hm hc
    rwa [mul_div_cancel₀ _ hc.ne'] at this
  linarith [hcm, hcm']

end Brier

section LogScore

/-- Log-score regret `∑ a, μ a * log (μ a / ν a)`, the finite KL divergence, with Lean's
conventions `log 0 = 0`. It is faithful only under the support condition
`∀ a, ν a = 0 → μ a = 0`; without it, mass where `ν` vanishes is charged nothing
(see `logRegret_pure_true_pure_false`). -/
noncomputable def logRegret (μ ν : FinDist α) : ℝ :=
  ∑ a, μ a * Real.log (μ a / ν a)

/-- Boundary: log regret of a law against itself is zero, including at zero-mass
outcomes where `Real.log (0 / 0) = Real.log 0 = 0`. -/
theorem logRegret_self (μ : FinDist α) : logRegret μ μ = 0 := by
  unfold logRegret
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases h : μ a = 0
  · simp [h]
  · simp [div_self h]

/-- The support condition in `PinskerBound` cannot be dropped for this definition:
opposite point masses have `TV = 1` but `logRegret = 0`, because `Real.log 0 = 0`. -/
theorem logRegret_pure_true_pure_false :
    logRegret (FinDist.pure true) (FinDist.pure false) = 0
      ∧ tv (FinDist.pure true) (FinDist.pure false) = 1 := by
  constructor
  · unfold logRegret
    rw [Fintype.sum_bool]
    simp
  · unfold tv
    rw [Fintype.sum_bool]
    norm_num

/-- Pinsker's inequality as a named proposition: `2 * TV ^ 2 ≤ logRegret` whenever the
support condition holds. It was previously carried as an explicit hypothesis (Mathlib has
measure-theoretic `klDiv` and data processing but no Pinsker inequality); it is now proved
below as `pinskerBound`, via `binaryPinsker` and sign-grouping. The `_of_pinsker` corollaries
are retained for compatibility; prefer the unconditional versions. -/
def PinskerBound (α : Type*) [Fintype α] : Prop :=
  ∀ μ ν : FinDist α, (∀ a, ν a = 0 → μ a = 0) → 2 * (tv μ ν) ^ 2 ≤ logRegret μ ν

/-- **Log score is dimension-free, modulo Pinsker.** Assuming `PinskerBound` (now proved
as `pinskerBound`; see `tv_le_sqrt_logRegret_div_two` for the unconditional form), log regret
`Δ` certifies `TV ≤ √(Δ / 2)` with constant `c = 2` independent of the alphabet size —
contrast the Brier cost `c = 4 / d` and its falsifier
`not_exists_dimension_free_brier_constant`. -/
theorem tv_le_sqrt_logRegret_div_two_of_pinsker (hP : PinskerBound α)
    (μ ν : FinDist α) (hsupp : ∀ a, ν a = 0 → μ a = 0) {Δ : ℝ}
    (hΔ : logRegret μ ν ≤ Δ) :
    tv μ ν ≤ Real.sqrt (Δ / 2) :=
  tv_le_sqrt_of_regret (by norm_num) ((hP μ ν hsupp).trans hΔ)

/-- Payoff form of the dimension-free log-score bound, modulo Pinsker. -/
theorem abs_expect_sub_le_sqrt_logRegret_div_two_of_pinsker (hP : PinskerBound α)
    (μ ν : FinDist α) (hsupp : ∀ a, ν a = 0 → μ a = 0) {Δ : ℝ}
    (hΔ : logRegret μ ν ≤ Δ)
    (u : α → ℝ) (hu₀ : ∀ a, 0 ≤ u a) (hu₁ : ∀ a, u a ≤ 1) :
    |(∑ a, μ a * u a) - ∑ a, ν a * u a| ≤ Real.sqrt (Δ / 2) :=
  abs_expect_sub_le_sqrt_of_regret (by norm_num) ((hP μ ν hsupp).trans hΔ) u hu₀ hu₁

/-- Padé lower bound for `log (1 + x)`. -/
private theorem two_mul_div_two_add_le_log_one_add {x : ℝ} (hx : 0 ≤ x) :
    2 * x / (2 + x) ≤ Real.log (1 + x) := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp
  · set F : ℝ → ℝ := fun t => Real.log (1 + t) - 2 * t / (2 + t) with hF
    set F' : ℝ → ℝ := fun t => t ^ 2 / ((1 + t) * (2 + t) ^ 2) with hF'
    have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) x, HasDerivAt F (F' t) t := by
      intro t ht
      have ht0 : (0 : ℝ) < t := ht.1
      have h1 : (1 : ℝ) + t ≠ 0 := by positivity
      have h2 : (2 : ℝ) + t ≠ 0 := by positivity
      have hlog : HasDerivAt (fun t => Real.log (1 + t)) (1 / (1 + t)) t := by
        have h := (Real.hasDerivAt_log h1).comp t
          ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t))
        refine h.congr_deriv ?_
        simp [one_div]
      have hrat : HasDerivAt (fun t => 2 * t / (2 + t)) (4 / (2 + t) ^ 2) t := by
        have h := ((hasDerivAt_id t).const_mul 2).div
          ((hasDerivAt_const t (2 : ℝ)).add (hasDerivAt_id t)) h2
        simp only [Pi.div_def, Pi.add_apply, id_eq] at h
        refine h.congr_deriv ?_
        field_simp
        ring
      have h := hlog.sub hrat
      refine h.congr_deriv ?_
      simp only [hF']
      field_simp
      ring
    have hcont : ContinuousOn F (Set.Icc 0 x) := by
      apply ContinuousOn.sub
      · exact (continuousOn_const.add continuousOn_id).log
          (fun t ht => ne_of_gt (by change (0 : ℝ) < 1 + t; linarith [ht.1]))
      · exact (continuousOn_const.mul continuousOn_id).div
          (continuousOn_const.add continuousOn_id)
          (fun t ht => ne_of_gt (by change (0 : ℝ) < 2 + t; linarith [ht.1]))
    obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope F F' hxpos hcont hderiv
    have hcpos : 0 ≤ F' c := by
      simp only [hF']
      exact div_nonneg (sq_nonneg c)
        (mul_nonneg (by linarith [hc.1]) (sq_nonneg _))
    have hFx : 0 ≤ F x := by
      have hF0 : F 0 = 0 := by simp [hF]
      simp only [hF0, sub_zero] at hceq
      have hdiv : 0 ≤ F x / x := hceq ▸ hcpos
      have hmul := mul_nonneg hdiv hxpos.le
      rwa [div_mul_cancel₀ _ hxpos.ne'] at hmul
    simp only [hF] at hFx
    linarith

private theorem four_mul_le_two_mul_div_add {δ a b : ℝ} (hδ : 0 ≤ δ) (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 2) : 4 * δ ≤ 2 * δ / a + 2 * δ / b := by
  have hab1 : a * b ≤ 1 := by nlinarith [sq_nonneg (a - b)]
  rw [div_add_div _ _ ha.ne' hb.ne', le_div_iff₀ (mul_pos ha hb)]
  have h1 : δ * (a * b) ≤ δ := by
    calc δ * (a * b) ≤ δ * 1 := mul_le_mul_of_nonneg_left hab1 hδ
    _ = δ := mul_one δ
  have h2 : 2 * δ * b + 2 * δ * a = 4 * δ := by
    have := congrArg (fun y => 2 * δ * y) hab
    linarith [this]
  nlinarith [h1, h2]

/-- **Binary Pinsker.** `2 (p - q) ^ 2 ≤ p * log (p / q) + (1 - p) * log ((1 - p) / (1 - q))`
for `p q ∈ [0, 1]`, under the support conditions at the endpoints (without them the
`log 0 = 0` convention makes the statement false, as in `logRegret_pure_true_pure_false`).

Proof: for `0 < q < 1`, the Bregman function
`F t = t log t - t log q + (1 - t) log (1 - t) - (1 - t) log (1 - q) - 2 (t - q) ^ 2`
satisfies `F q = 0` and
`F' t = log t - log q - (log (1 - t) - log (1 - q)) - 4 (t - q)`.
The Padé bound `log (1 + x) ≥ 2x / (2 + x)` (`x ≥ 0`) applied to both log-ratios gives
`|log (t / q) - log ((1 - t) / (1 - q))| ≥ 2|t - q| * (1 / (t + q) + 1 / (2 - t - q))`,
and the two denominators sum to `2`, so the reciprocal sum is at least `2` and
`F'` has the sign of `t - q`. The mean value theorem then gives `F p ≥ F q = 0`.
The constant `2` is sharp as `p → q` (where `F'' q = 1 / (q (1 - q)) - 4 ≥ 0`, with
equality at `q = 1 / 2`). -/
theorem binaryPinsker {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hsupp1 : q = 0 → p = 0) (hsupp2 : 1 - q = 0 → 1 - p = 0) :
    2 * (p - q) ^ 2 ≤ p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) := by
  rcases eq_or_lt_of_le hq0 with hq | hqpos
  · -- q = 0, p = 0
    have hp : p = 0 := hsupp1 hq.symm
    simp [hp, ← hq]
  rcases eq_or_lt_of_le hq1 with hq | hqlt
  · -- q = 1, p = 1
    have hp : 1 - p = 0 := hsupp2 (by linarith)
    have hp1' : p = 1 := by linarith
    simp [hp1', ← hq]
  -- 0 < q < 1
  set F : ℝ → ℝ := fun t => t * Real.log t - t * Real.log q
    + (1 - t) * Real.log (1 - t) - (1 - t) * Real.log (1 - q) - 2 * (t - q) ^ 2 with hF
  set F' : ℝ → ℝ := fun t => Real.log t - Real.log q
    - (Real.log (1 - t) - Real.log (1 - q)) - 4 * (t - q) with hF'
  have hFq : F q = 0 := by simp [hF]
  have hFp : F p = p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q))
      - 2 * (p - q) ^ 2 := by
    have e1 : p * Real.log (p / q) = p * Real.log p - p * Real.log q := by
      rcases eq_or_lt_of_le hp0 with hp | hp
      · simp [← hp]
      · rw [Real.log_div hp.ne' hqpos.ne']; ring
    have e2 : (1 - p) * Real.log ((1 - p) / (1 - q))
        = (1 - p) * Real.log (1 - p) - (1 - p) * Real.log (1 - q) := by
      rcases eq_or_lt_of_le (show (0 : ℝ) ≤ 1 - p by linarith) with hp | hp
      · simp [← hp]
      · rw [Real.log_div hp.ne' (by linarith : (1 : ℝ) - q ≠ 0)]; ring
    simp only [hF]
    rw [e1, e2]
    ring
  have hcont : Continuous F := by
    simp only [hF]
    fun_prop
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (F' t) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht.1
    have ht1 : (1 : ℝ) - t ≠ 0 := by linarith [ht.2]
    have h1 : HasDerivAt (fun t => t * Real.log t) (Real.log t + 1) t :=
      Real.hasDerivAt_mul_log ht0
    have h2 : HasDerivAt (fun t => t * Real.log q) (Real.log q) t := by
      simpa using (hasDerivAt_id t).mul_const (Real.log q)
    have h3 : HasDerivAt (fun t => (1 - t) * Real.log (1 - t))
        (-(Real.log (1 - t) + 1)) t := by
      have h := (Real.hasDerivAt_mul_log ht1).comp t
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))
      refine h.congr_deriv ?_
      ring
    have h4 : HasDerivAt (fun t => (1 - t) * Real.log (1 - q)) (-Real.log (1 - q)) t := by
      have h := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const
        (Real.log (1 - q))
      refine h.congr_deriv ?_
      ring
    have h5 : HasDerivAt (fun t => 2 * (t - q) ^ 2) (4 * (t - q)) t := by
      have h := (((hasDerivAt_id t).sub_const q).pow 2).const_mul 2
      refine h.congr_deriv ?_
      simp only [id_eq]
      ring
    have h := (((h1.sub h2).add h3).sub h4).sub h5
    refine h.congr_deriv ?_
    simp only [hF']
    ring
  -- sign of F'
  have hsign_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, q < t → 0 ≤ F' t := by
    intro t ht hqt
    have hδ : (0 : ℝ) < t - q := by linarith
    have hqne : q ≠ 0 := hqpos.ne'
    have ht1ne : (1 : ℝ) - t ≠ 0 := by linarith [ht.2]
    have hsumne : t + q ≠ 0 := ne_of_gt (by linarith [ht.1, hqpos])
    have hdiffne : (2 : ℝ) - t - q ≠ 0 := by linarith [ht.2, hqlt]
    have e1 : Real.log t - Real.log q = Real.log (1 + (t - q) / q) := by
      rw [show (1 : ℝ) + (t - q) / q = t / q by field_simp; ring,
        Real.log_div (ne_of_gt ht.1) hqpos.ne']
    have e2 : -(Real.log (1 - t) - Real.log (1 - q))
        = Real.log (1 + (t - q) / (1 - t)) := by
      rw [show (1 : ℝ) + (t - q) / (1 - t) = (1 - q) / (1 - t) by
          field_simp; ring,
        Real.log_div (by linarith : (1 : ℝ) - q ≠ 0) (by linarith [ht.2])]
      ring
    have b1 := two_mul_div_two_add_le_log_one_add (x := (t - q) / q)
      (div_nonneg hδ.le hqpos.le)
    have b2 := two_mul_div_two_add_le_log_one_add (x := (t - q) / (1 - t))
      (div_nonneg hδ.le (by linarith [ht.2]))
    have s1 : 2 * ((t - q) / q) / (2 + (t - q) / q) = 2 * (t - q) / (t + q) := by
      field_simp
      ring
    have s2 : 2 * ((t - q) / (1 - t)) / (2 + (t - q) / (1 - t))
        = 2 * (t - q) / (2 - t - q) := by
      have hden : (2 : ℝ) + (t - q) / (1 - t) = (2 - t - q) / (1 - t) := by
        field_simp
        ring
      rw [hden]
      field_simp
    rw [s1] at b1
    rw [s2] at b2
    have hrec := four_mul_le_two_mul_div_add hδ.le (a := t + q) (b := 2 - t - q)
      (by linarith [ht.1, hqpos]) (by linarith [ht.2, hqlt]) (by ring)
    simp only [hF']
    linarith [b1, b2, hrec, e1, e2]
  have hsign_neg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, t < q → F' t ≤ 0 := by
    intro t ht htq
    have hδ : (0 : ℝ) < q - t := by linarith
    have htne : t ≠ 0 := ne_of_gt ht.1
    have h1qne : (1 : ℝ) - q ≠ 0 := by linarith
    have hsumne : t + q ≠ 0 := ne_of_gt (by linarith [ht.1, hqpos])
    have hdiffne : (2 : ℝ) - t - q ≠ 0 := by linarith [ht.2, hqlt]
    have e1 : -(Real.log t - Real.log q) = Real.log (1 + (q - t) / t) := by
      rw [show (1 : ℝ) + (q - t) / t = q / t by field_simp; ring,
        Real.log_div hqpos.ne' (ne_of_gt ht.1)]
      ring
    have e2 : Real.log (1 - t) - Real.log (1 - q)
        = Real.log (1 + (q - t) / (1 - q)) := by
      rw [show (1 : ℝ) + (q - t) / (1 - q) = (1 - t) / (1 - q) by
          field_simp; ring,
        Real.log_div (by linarith [ht.2]) (by linarith : (1 : ℝ) - q ≠ 0)]
    have b1 := two_mul_div_two_add_le_log_one_add (x := (q - t) / t)
      (div_nonneg hδ.le ht.1.le)
    have b2 := two_mul_div_two_add_le_log_one_add (x := (q - t) / (1 - q))
      (div_nonneg hδ.le (by linarith))
    have s1 : 2 * ((q - t) / t) / (2 + (q - t) / t) = 2 * (q - t) / (t + q) := by
      have hden : (2 : ℝ) + (q - t) / t = (t + q) / t := by
        field_simp
        ring
      rw [hden]
      field_simp
    have s2 : 2 * ((q - t) / (1 - q)) / (2 + (q - t) / (1 - q))
        = 2 * (q - t) / (2 - t - q) := by
      have hden : (2 : ℝ) + (q - t) / (1 - q) = (2 - t - q) / (1 - q) := by
        field_simp
        ring
      rw [hden]
      field_simp
    rw [s1] at b1
    rw [s2] at b2
    have hrec := four_mul_le_two_mul_div_add hδ.le (a := t + q) (b := 2 - t - q)
      (by linarith [ht.1, hqpos]) (by linarith [ht.2, hqlt]) (by ring)
    simp only [hF']
    linarith [b1, b2, hrec, e1, e2]
  -- MVT
  have hFp_nonneg : 0 ≤ F p := by
    rcases lt_trichotomy p q with hpq | hpq | hpq
    · obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope F F' hpq
        hcont.continuousOn
        (fun t ht => hderiv t ⟨lt_of_le_of_lt hp0 ht.1, lt_trans ht.2 hqlt⟩)
      have hcneg : F' c ≤ 0 := hsign_neg c
        ⟨lt_of_le_of_lt hp0 hc.1, lt_trans hc.2 hqlt⟩ hc.2
      rw [hFq] at hceq
      have hdiv : (0 - F p) / (q - p) ≤ 0 := hceq ▸ hcneg
      have hmul := mul_nonpos_of_nonpos_of_nonneg hdiv (by linarith : (0 : ℝ) ≤ q - p)
      rw [div_mul_cancel₀ _ (by linarith : q - p ≠ 0)] at hmul
      linarith
    · rw [hpq, hFq]
    · obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope F F' hpq
        hcont.continuousOn
        (fun t ht => hderiv t ⟨lt_trans hqpos ht.1, lt_of_lt_of_le ht.2 hp1⟩)
      have hcpos : 0 ≤ F' c := hsign_pos c
        ⟨lt_trans hqpos hc.1, lt_of_lt_of_le hc.2 hp1⟩ hc.1
      rw [hFq] at hceq
      have hdiv : 0 ≤ (F p - 0) / (p - q) := hceq ▸ hcpos
      have hmul := mul_nonneg hdiv (by linarith : (0 : ℝ) ≤ p - q)
      rw [div_mul_cancel₀ _ (by linarith : p - q ≠ 0)] at hmul
      linarith
  rw [hFp] at hFp_nonneg
  linarith

/-- Log-sum inequality for one block: grouping outcomes cannot increase log regret.
Per term, `μ a * log (μ a / ν a) ≥ μ a * log (P / Q) + (μ a - P * ν a / Q)` where
`P`, `Q` are the block masses, from `log t ≤ t - 1`; the correction telescopes to `0`. -/
private theorem sum_mul_log_div_ge (s : Finset α) (μ ν : FinDist α)
    (hsupp : ∀ a, ν a = 0 → μ a = 0) :
    (∑ a ∈ s, μ a) * Real.log ((∑ a ∈ s, μ a) / (∑ a ∈ s, ν a))
      ≤ ∑ a ∈ s, μ a * Real.log (μ a / ν a) := by
  set P : ℝ := ∑ a ∈ s, μ a with hP
  set Q : ℝ := ∑ a ∈ s, ν a with hQ
  have hPnn : 0 ≤ P := Finset.sum_nonneg fun a _ => μ.nonneg a
  have hQnn : 0 ≤ Q := Finset.sum_nonneg fun a _ => ν.nonneg a
  rcases eq_or_lt_of_le hPnn with hP0 | hPpos
  · -- P = 0: every μ a = 0 on s, both sides 0
    have hμ : ∀ a ∈ s, μ a = 0 := by
      have h := (Finset.sum_eq_zero_iff_of_nonneg
        (fun a _ => μ.nonneg a)).mp hP0.symm
      exact h
    have hsum0 : ∑ a ∈ s, μ a * Real.log (μ a / ν a) = 0 :=
      Finset.sum_eq_zero fun a ha => by rw [hμ a ha]; simp
    simp [← hP0, hsum0]
  rcases eq_or_lt_of_le hQnn with hQ0 | hQpos
  · -- Q = 0: every ν a = 0, hence μ a = 0, contradicting P > 0 unless both zero
    have hν : ∀ a ∈ s, ν a = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => ν.nonneg a)).mp hQ0.symm
    have hμ : ∀ a ∈ s, μ a = 0 := fun a ha => hsupp a (hν a ha)
    have : P = 0 := Finset.sum_eq_zero hμ
    linarith
  -- per-term bound, then sum
  have hterm : ∀ a ∈ s, μ a * Real.log (P / Q) + (μ a - P * ν a / Q)
      ≤ μ a * Real.log (μ a / ν a) := by
    intro a _
    rcases eq_or_lt_of_le (μ.nonneg a) with hμ0 | hμpos
    · have hμa : μ a = 0 := hμ0.symm
      rw [hμa]
      simp only [zero_mul, zero_add, zero_sub]
      exact neg_nonpos.mpr
        (div_nonneg (mul_nonneg hPpos.le (ν.nonneg a)) hQpos.le)
    · have hνpos : 0 < ν a := by
        rcases eq_or_lt_of_le (ν.nonneg a) with hν0 | hνpos
        · exact absurd (hsupp a hν0.symm) hμpos.ne'
        · exact hνpos
      have hμpos' : 0 < μ a := hμpos
      have hνpos' : 0 < ν a := hνpos
      have hμne : μ a ≠ 0 := hμpos'.ne'
      have hQne : Q ≠ 0 := hQpos.ne'
      have hlog : Real.log (P * ν a / (Q * μ a)) ≤ P * ν a / (Q * μ a) - 1 :=
        Real.log_le_sub_one_of_pos
          (div_pos (mul_pos hPpos hνpos') (mul_pos hQpos hμpos'))
      have heq : Real.log (μ a / ν a) - Real.log (P / Q)
          = -Real.log (P * ν a / (Q * μ a)) := by
        rw [Real.log_div hμpos'.ne' hνpos'.ne', Real.log_div hPpos.ne' hQpos.ne',
          Real.log_div (mul_ne_zero hPpos.ne' hνpos'.ne')
            (mul_ne_zero hQpos.ne' hμpos'.ne'),
          Real.log_mul hPpos.ne' hνpos'.ne', Real.log_mul hQpos.ne' hμpos'.ne']
        ring
      have hmul : μ a * (P * ν a / (Q * μ a)) = P * ν a / Q := by
        field_simp
      have h := mul_le_mul_of_nonneg_left hlog hμpos'.le
      rw [mul_sub, hmul, mul_one] at h
      -- μ log(μ/ν) - μ log(P/Q) = -μ log(Pν/(Qμ)) ≥ μ - Pν/Q
      have hdiff : μ a * Real.log (μ a / ν a) - μ a * Real.log (P / Q)
          = -(μ a * Real.log (P * ν a / (Q * μ a))) := by
        rw [← mul_sub, heq]
        ring
      linarith [h, hdiff]
  calc P * Real.log (P / Q)
      = ∑ a ∈ s, (μ a * Real.log (P / Q) + (μ a - P * ν a / Q)) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        have hsum : ∑ a ∈ s, (μ a - P * ν a / Q) = 0 := by
          have hdiv : ∑ a ∈ s, P * ν a / Q = P := by
            rw [← Finset.sum_div, ← Finset.mul_sum, ← hQ,
              mul_div_cancel_right₀ P hQpos.ne']
          rw [Finset.sum_sub_distrib, hdiv, ← hP, sub_self]
        rw [hsum, add_zero]
    _ ≤ ∑ a ∈ s, μ a * Real.log (μ a / ν a) := Finset.sum_le_sum hterm

/-- **Pinsker's inequality, finite case, unconditional.**
`2 * TV(μ, ν) ^ 2 ≤ logRegret μ ν` under the support condition, with constant `2`
independent of the alphabet size. Proof: group outcomes by the sign of `μ a - ν a`;
the log-sum inequality (`sum_mul_log_div_ge`) reduces each block to its total masses
`p`, `q` (and complements `1 - p`, `1 - q`), total variation is `p - q`, and
`binaryPinsker` closes. This discharges the hypothesis `PinskerBound` — see
`pinskerBound`. -/
theorem two_mul_tv_sq_le_logRegret (μ ν : FinDist α)
    (hsupp : ∀ a, ν a = 0 → μ a = 0) :
    2 * (tv μ ν) ^ 2 ≤ logRegret μ ν := by
  classical
  set A : Finset α := Finset.univ.filter (fun a => ν a ≤ μ a) with hA
  set B : Finset α := Finset.univ.filter (fun a => ¬ ν a ≤ μ a) with hB
  set p : ℝ := ∑ a ∈ A, μ a with hp
  set q : ℝ := ∑ a ∈ A, ν a with hq
  set p' : ℝ := ∑ a ∈ B, μ a with hp'
  set q' : ℝ := ∑ a ∈ B, ν a with hq'
  have hpnn : 0 ≤ p := Finset.sum_nonneg fun a _ => μ.nonneg a
  have hqnn : 0 ≤ q := Finset.sum_nonneg fun a _ => ν.nonneg a
  have hp'nn : 0 ≤ p' := Finset.sum_nonneg fun a _ => μ.nonneg a
  have hq'nn : 0 ≤ q' := Finset.sum_nonneg fun a _ => ν.nonneg a
  have hpsum : p + p' = 1 := by
    have h := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun a => ν a ≤ μ a) (fun a => μ a)
    have hμ1 : ∑ a, μ a = 1 := μ.sum_one
    rw [hμ1] at h
    exact h
  have hqsum : q + q' = 1 := by
    have h := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun a => ν a ≤ μ a) (fun a => ν a)
    have hν1 : ∑ a, ν a = 1 := ν.sum_one
    rw [hν1] at h
    exact h
  have htv : tv μ ν = p - q := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun a => ν a ≤ μ a) (fun a => |μ a - ν a|)
    have hA' : ∑ a ∈ A, |μ a - ν a| = p - q := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a ha =>
        abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp ha).2)
    have hB' : ∑ a ∈ B, |μ a - ν a| = q' - p' := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hlt : μ a < ν a := lt_of_not_ge (Finset.mem_filter.mp ha).2
      rw [abs_of_neg (by linarith)]
      ring
    unfold tv
    rw [← hsplit, hA', hB']
    linarith [hpsum, hqsum]
  have hblockA := sum_mul_log_div_ge A μ ν hsupp
  have hblockB := sum_mul_log_div_ge B μ ν hsupp
  simp only [← hp, ← hq] at hblockA
  simp only [← hp', ← hq'] at hblockB
  have hlogsplit : logRegret μ ν
      = (∑ a ∈ A, μ a * Real.log (μ a / ν a))
        + ∑ a ∈ B, μ a * Real.log (μ a / ν a) := by
    unfold logRegret
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun a => ν a ≤ μ a) (fun a => μ a * Real.log (μ a / ν a))).symm
  have hsupp1 : q = 0 → p = 0 := by
    intro hq0
    have hν : ∀ a ∈ A, ν a = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => ν.nonneg a)).mp hq0
    exact Finset.sum_eq_zero fun a ha => hsupp a (hν a ha)
  have hsupp2 : 1 - q = 0 → 1 - p = 0 := by
    intro hq0
    have hq'0 : q' = 0 := by linarith [hqsum]
    have hν : ∀ a ∈ B, ν a = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => ν.nonneg a)).mp hq'0
    have hp'0 : p' = 0 := Finset.sum_eq_zero fun a ha => hsupp a (hν a ha)
    linarith [hpsum]
  have hbin := binaryPinsker hpnn (by linarith [hpsum, hp'nn]) hqnn
    (by linarith [hqsum, hq'nn]) hsupp1 hsupp2
  have hp'eq : p' = 1 - p := by linarith [hpsum]
  have hq'eq : q' = 1 - q := by linarith [hqsum]
  rw [hp'eq, hq'eq] at hblockB
  rw [htv, hlogsplit]
  linarith [hbin, hblockA, hblockB]

/-- `PinskerBound` holds on every finite alphabet: the hypothesis is discharged. -/
theorem pinskerBound : PinskerBound α :=
  fun μ ν hsupp => two_mul_tv_sq_le_logRegret μ ν hsupp

/-- **Log score is dimension-free, unconditional.** Log regret `Δ` certifies
`TV ≤ √(Δ / 2)` with constant `c = 2` independent of the alphabet size — contrast the
Brier cost `c = 4 / d` and its falsifier `not_exists_dimension_free_brier_constant`. -/
theorem tv_le_sqrt_logRegret_div_two
    (μ ν : FinDist α) (hsupp : ∀ a, ν a = 0 → μ a = 0) {Δ : ℝ}
    (hΔ : logRegret μ ν ≤ Δ) :
    tv μ ν ≤ Real.sqrt (Δ / 2) :=
  tv_le_sqrt_logRegret_div_two_of_pinsker pinskerBound μ ν hsupp hΔ

/-- Payoff form of the dimension-free log-score bound, unconditional: every payoff in
`[0, 1]` loses at most `√(Δ / 2)`. -/
theorem abs_expect_sub_le_sqrt_logRegret_div_two
    (μ ν : FinDist α) (hsupp : ∀ a, ν a = 0 → μ a = 0) {Δ : ℝ}
    (hΔ : logRegret μ ν ≤ Δ)
    (u : α → ℝ) (hu₀ : ∀ a, 0 ≤ u a) (hu₁ : ∀ a, u a ≤ 1) :
    |(∑ a, μ a * u a) - ∑ a, ν a * u a| ≤ Real.sqrt (Δ / 2) :=
  abs_expect_sub_le_sqrt_logRegret_div_two_of_pinsker pinskerBound μ ν hsupp hΔ u hu₀ hu₁

/-- Under the support condition log regret is nonnegative: it is the finite KL
divergence. This is Pinsker at `TV ≥ 0`; without support it fails, since the
`log 0 = 0` convention can make `logRegret` negative
(`GarblingKernel.logRegret_garble_support_necessary`). -/
theorem logRegret_nonneg_of_support (μ ν : FinDist α)
    (hsupp : ∀ a, ν a = 0 → μ a = 0) : 0 ≤ logRegret μ ν := by
  have h := two_mul_tv_sq_le_logRegret μ ν hsupp
  have h2 : (0 : ℝ) ≤ 2 * (tv μ ν) ^ 2 := by positivity
  linarith

end LogScore

end MathEconLib.Probability.ScoreRegret
