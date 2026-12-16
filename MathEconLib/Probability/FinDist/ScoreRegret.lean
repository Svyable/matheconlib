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
  `2 * TV ^ 2 ≤ logRegret` would give the dimension-free constant `c = 2`. Mathlib has
  measure-theoretic `klDiv` and its data-processing inequality but, as of this writing, no
  Pinsker inequality, so the log-score corollary here is hypothesis-shaped: it takes the
  Pinsker bound as an explicit hypothesis (`PinskerBound`) and derives
  `TV ≤ √(Δ / 2)` with no dependence on `d`
  (`tv_le_sqrt_logRegret_div_two_of_pinsker`). The exact wall is the missing binary Pinsker
  lemma `2 * (p - q) ^ 2 ≤ p * log (p / q) + (1 - p) * log ((1 - p) / (1 - q))`; the finite
  case then follows by grouping outcomes by the sign of `μ a - ν a` (log-sum inequality).
  The support hypothesis in `PinskerBound` is necessary with this definition: Lean's
  `Real.log 0 = 0` makes `logRegret (pure true) (pure false) = 0` while the total variation
  is `1`, so the unrestricted statement is false, not merely unproved
  (`logRegret_pure_true_pure_false`).

## Labels

Everything here is classical: Blackwell garbling, proper scoring rules, Cauchy–Schwarz, and
Pinsker. No novelty is claimed; the contribution is the exact interface, the sharp Brier
dimension cost, and the named Pinsker wall, in a form the replay bound can consume.

## References

* David Blackwell (1953), *Equivalent Comparisons of Experiments*, *Annals of Mathematical
  Statistics* **24**(2), 265–272. [DOI](https://doi.org/10.1214/aoms/1177729032).
* Glenn W. Brier (1950), *Verification of Forecasts Expressed in Terms of Probability*,
  *Monthly Weather Review* **78**(1), 1–3.
  [DOI](https://doi.org/10.1175/1520-0493(1950)078%3C0001:VOFEIT%3E2.0.CO;2).
* Mark S. Pinsker (1964), *Information and Information Stability of Random Variables and
  Processes*. The inequality `KL ≥ 2 TV ^ 2` is his; it is assumed, not proved, below.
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

/-- Pinsker's inequality as an explicit hypothesis: `2 * TV ^ 2 ≤ logRegret` whenever the
support condition holds. Mathlib currently has no Pinsker inequality (it has measure-theoretic
`klDiv` and data processing), so this is the named wall; the missing lemma is the binary case
`2 * (p - q) ^ 2 ≤ p * log (p / q) + (1 - p) * log ((1 - p) / (1 - q))`, after which the
finite case follows by grouping outcomes by the sign of `μ a - ν a`. -/
def PinskerBound (α : Type*) [Fintype α] : Prop :=
  ∀ μ ν : FinDist α, (∀ a, ν a = 0 → μ a = 0) → 2 * (tv μ ν) ^ 2 ≤ logRegret μ ν

/-- **Log score is dimension-free, modulo Pinsker.** Assuming `PinskerBound`, log regret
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

end LogScore

end MathEconLib.Probability.ScoreRegret
