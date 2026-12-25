/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.BellmanResidualControl
public import MathEconLib.GameTheory.Strategic.OccupancyCertificate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discounted occupancy measures and certificates for constrained control

For a finite Markov decision problem with discount `β < 1` and initial law `ν`, a randomized
stationary policy `π` induces the normalized discounted state-action occupancy

`x_π(s, a) = (1 - β) ∑ₜ βᵗ Pr_ν^π(sₜ = s, aₜ = a)`.

The state part is the discounted visitation distribution `occupancy` built on the stationary
evaluation vocabulary (one decision maker, a `Unit` player set), mixed over `ν`; nothing about
it is rebuilt here. This file proves the classical occupation-measure correspondence of
constrained Markov decision processes (Altman, 1999, Chapter 3) for finite problems, in exact
form:

* every policy's occupancy satisfies the nonnegative Bellman flow equations
  (`isOccupancy_occupancyMeasure`);
* every nonnegative solution of the flow equations is the occupancy of a randomized policy,
  read off by normalizing each row where the state has positive occupancy and choosing an
  *arbitrary* feasible randomization where it has none (`occupancyMeasure_policyOf`);
* the policies with a given occupancy are exactly those that agree with the normalized rows
  on positive-occupancy states and are unrestricted elsewhere
  (`occupancyMeasure_eq_iff`);
* every reward or cost table is evaluated linearly: normalized discounted value under `π` is
  the occupancy-weighted table (`pair_occupancyMeasure`), so the attainable value and
  resource-use vectors of randomized policies are exactly the linear images of the flow
  polytope (`exists_policy_iff_exists_occupancy`).

For an arbitrary finite family of resource constraints the file proves certificates for the
linear program (LP duality, weak form). A dual certificate is a vector of nonnegative shadow
prices `p` and a table `v` such that every feasible recentered reward of the Lagrangian
problem `r - ∑ₖ pₖ cₖ` at `v` is nonpositive; the recentering is the canonical residual
coordinate of `BellmanResidualControl`. The duality gap of any flow solution is an exact
ledger of nonnegative terms, occupancy-weighted Bellman slack plus priced budget slack
(`dualBound_sub_pair_eq`), so feasibility gives weak duality and zero gap is exactly
complementary slackness (`pair_eq_dualBound_iff`). A primal-dual pair with complementary
slackness certifies a policy optimal among all randomized stationary policies that meet the
budgets (`policyOf_optimal_of_certificate`). With the optimal value table of the Lagrangian
problem every nonnegative price vector is a dual certificate, by nonpositivity of its
canonical residual reward (`value_le_lagrangianBound`).

The converse to the certificate theorem, existence of optimal prices (strong LP duality)
under feasibility alone, is in `ConstrainedDuality`.

## Main declarations

* `occupancy_expect_eq_value`, `occupancy_flow`, `expect_eq_of_flow`: the discounted
  occupancy of a stationary profile is the unique solution of its flow equations.
* `IsOccupancy`: the nonnegative normalized Bellman flow polytope.
* `occupancyMeasure`, `policyOf`, `occupancyMeasure_policyOf`, `occupancyMeasure_eq_iff`.
* `pair_occupancyMeasure`, `exists_policy_iff_exists_occupancy`.
* `lagrangian`, `dualBound`, `dualBound_sub_pair_eq`, `pair_le_dualBound`,
  `pair_eq_dualBound_iff`, `pair_le_of_certificate`, `policyOf_optimal_of_certificate`,
  `value_le_lagrangianBound`.

## References

* Eitan Altman (1999), *Constrained Markov Decision Processes*, Chapman and Hall/CRC.
* Cyrus Derman (1970), *Finite State Markovian Decision Processes*, Academic Press.

## Tags

constrained Markov decision process, occupation measure, linear programming duality,
complementary slackness, randomized policies
-/

@[expose] public noncomputable section

open MathEconLib.Probability NNReal

/-! ### Discounted occupancy is the unique solution of its flow equations -/

namespace MathEconLib.GameTheory.StrategicGame.StationaryEvaluation

variable {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type*} [∀ s i, Fintype (A s i)]
variable (P : ∀ s, (∀ i, A s i) → FinDist S) (σ : ∀ s, FiniteMixedStrategy (A s))
variable (β : ℝ≥0)

/-- The value table of a state reward `w`: the discounted sum of `w` along the chain. -/
abbrev stateValue (hβ : β < 1) (w : S → ℝ) : S → ℝ :=
  value P σ (fun s _ ↦ w s) β hβ

theorem step_stateReward (w v : S → ℝ) (s : S) :
    step P σ (fun s _ ↦ w s) β v s = w s + β * transport P σ v s := by
  simp only [step, FinDist.expect_const, transport]

/-- The value table of a state reward solves `u = w + β P u`. -/
theorem stateValue_eq (hβ : β < 1) (w : S → ℝ) (s : S) :
    stateValue P σ β hβ w s = w s + β * transport P σ (stateValue P σ β hβ w) s := by
  change value P σ (fun s _ ↦ w s) β hβ s =
    w s + β * transport P σ (value P σ (fun s _ ↦ w s) β hβ) s
  conv_lhs => rw [← step_value P σ (fun s _ ↦ w s) β hβ]
  exact step_stateReward P σ β w _ s

theorem transport_add_mul (w u : S → ℝ) (c : ℝ) (s : S) :
    transport P σ (fun t ↦ w t + c * u t) s = transport P σ w s + c * transport P σ u s := by
  simp only [transport]
  rw [show (fun t ↦ w t + c * u t) = w + c • u from rfl, FinDist.expect_add,
    FinDist.expect_smul, smul_eq_mul]

/-- Transport commutes with evaluation: the value of the transported reward is the
transported value. -/
theorem stateValue_transport (hβ : β < 1) (w : S → ℝ) :
    stateValue P σ β hβ (transport P σ w) = transport P σ (stateValue P σ β hβ w) := by
  symm
  apply eq_value_of_step_eq
  funext s
  rw [step_stateReward]
  have h : stateValue P σ β hβ w =
      fun t ↦ w t + β * transport P σ (stateValue P σ β hβ w) t :=
    funext (stateValue_eq P σ β hβ w)
  conv_rhs => rw [h]
  rw [transport_add_mul]

/-- The occupancy expectation of a state reward is the normalized value of that reward. -/
theorem occupancy_expect_eq_value (hβ : β < 1) (s : S) (w : S → ℝ) :
    (occupancy P σ β hβ s).expect w = (1 - (β : ℝ)) * stateValue P σ β hβ w s := by
  rw [occupancy_expect]
  congr 1
  have hres : residual P σ (fun s _ ↦ w s) β 0 = w := by
    funext x
    simp only [residual, Pi.sub_apply, step_stateReward, Pi.zero_apply, sub_zero]
    rw [show transport P σ 0 x = 0 from transport_zero_apply P σ x]
    ring
  have h := value_sub_eq_tsum P σ (fun s _ ↦ w s) β hβ 0 s
  rw [hres, Pi.zero_apply, sub_zero] at h
  exact h.symm

/-- **Occupancy flow.** The discounted occupancy from `s` satisfies the flow equations, in
test-function form: `μₛ(w) = (1 - β) w(s) + β μₛ(P w)`. -/
theorem occupancy_flow (hβ : β < 1) (s : S) (w : S → ℝ) :
    (occupancy P σ β hβ s).expect w =
      (1 - (β : ℝ)) * w s + β * (occupancy P σ β hβ s).expect (transport P σ w) := by
  rw [occupancy_expect_eq_value, occupancy_expect_eq_value, stateValue_transport,
    stateValue_eq P σ β hβ w s]
  ring

/-- **Uniqueness.** Any signed weighting `d` of states that satisfies the flow equations
started from `ν` integrates every state function as the `ν`-mixture of the discounted
occupancies does. -/
theorem expect_eq_of_flow (hβ : β < 1) (ν : FinDist S) (d : S → ℝ)
    (hd : ∀ w : S → ℝ, ∑ s, d s * w s =
      (1 - (β : ℝ)) * ν.expect w + β * ∑ s, d s * transport P σ w s) (f : S → ℝ) :
    ∑ s, d s * f s = ν.expect (fun s ↦ (occupancy P σ β hβ s).expect f) := by
  set u := stateValue P σ β hβ f
  have hf : f = fun t ↦ u t - β * transport P σ u t := by
    funext t
    have := stateValue_eq P σ β hβ f t
    linarith
  have hsplit : ∑ s, d s * f s = ∑ s, d s * u s - β * ∑ s, d s * transport P σ u s := by
    conv_lhs => rw [hf]
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun s _ ↦ by ring)
  rw [hsplit, hd u]
  have hocc : (fun s ↦ (occupancy P σ β hβ s).expect f) = fun s ↦ (1 - (β : ℝ)) * u s :=
    funext fun s ↦ occupancy_expect_eq_value P σ β hβ s f
  rw [hocc, show (fun s ↦ (1 - (β : ℝ)) * u s) = (1 - (β : ℝ)) • u from rfl,
    FinDist.expect_smul, smul_eq_mul]
  ring

end MathEconLib.GameTheory.StrategicGame.StationaryEvaluation

/-! ### Randomized policies of a finite Markov decision problem -/

namespace MathEconLib.DynamicProgramming.FiniteMarkovDecisionProblem

open MathEconLib.GameTheory.StrategicGame

variable {S A : Type*} [Fintype S] (D : FiniteMarkovDecisionProblem S A)

/-- The feasible menu at `s`, as a finite type. -/
abbrev Menu (s : S) : Type _ := {a // a ∈ D.feasible s}

/-- The transition row of a state-action pair as a finite distribution. -/
def row (s : S) (a : A) : FinDist S :=
  ⟨D.transitionProb s a, D.transitionProb_nonneg s a, D.transitionProb_sum s a⟩

theorem row_expect (s : S) (a : A) (v : S → ℝ) :
    (D.row s a).expect v = D.expectedContinuation v s a := by
  simp only [FinDist.expect_eq_sum, smul_eq_mul, expectedContinuation]
  rfl

/-- The single-agent problem in the stationary evaluation vocabulary: one player
(`Unit`) whose actions at `s` are the feasible menu. -/
def gameRow : ∀ s, (∀ _ : Unit, D.Menu s) → FinDist S := fun s a ↦ D.row s (a ()).1

/-- A randomized feasible policy as a stationary profile of the one player. -/
def gameProfile (π : ∀ s, FinDist (D.Menu s)) :
    ∀ s, FiniteMixedStrategy (fun _ : Unit ↦ D.Menu s) :=
  fun s _ ↦ π s

/-- A reward table read on the one player's profiles. -/
def gameReward (r : S → A → ℝ) : ∀ s, (∀ _ : Unit, D.Menu s) → ℝ :=
  fun s a ↦ r s (a ()).1

theorem productD_unit_expect {X : Type*} [Fintype X] (d : FinDist X)
    (f : (Unit → X) → ℝ) :
    (FinDist.productD (fun _ : Unit ↦ d)).expect f = d.expect (fun a ↦ f (fun _ ↦ a)) := by
  rw [FinDist.expect_eq_sum, FinDist.expect_eq_sum]
  refine Fintype.sum_equiv (Equiv.funUnique Unit X) _ _ fun x ↦ ?_
  have hp : (FinDist.productD (fun _ : Unit ↦ d)).pmf x = d.pmf (x ()) := by
    change (∏ i : Unit, d (x i)) = d (x ())
    rw [Fintype.prod_unique]
  rw [hp]
  rfl

theorem transport_game (π : ∀ s, FinDist (D.Menu s)) (w : S → ℝ) (s : S) :
    StationaryEvaluation.transport D.gameRow (D.gameProfile π) w s =
      (π s).expect (fun b ↦ D.expectedContinuation w s b.1) := by
  rw [StationaryEvaluation.transport, expect_mixedTransitionRow]
  exact (productD_unit_expect (π s) _).trans
    (congrArg _ (funext fun b ↦ D.row_expect s b.1 w))

theorem step_game (π : ∀ s, FinDist (D.Menu s)) (r : S → A → ℝ) (β : ℝ≥0) (v : S → ℝ)
    (s : S) :
    StationaryEvaluation.step D.gameRow (D.gameProfile π) (D.gameReward r) β v s =
      (π s).expect (fun b ↦ r s b.1) +
        β * (π s).expect (fun b ↦ D.expectedContinuation v s b.1) := by
  rw [StationaryEvaluation.step, ← StationaryEvaluation.transport, transport_game]
  exact congrArg (· + _) (productD_unit_expect (π s) _)

/-- The value table of reward `r` under the randomized policy `π`: the unique fixed point of
one period of play under `π` (the stationary evaluation `value`). -/
def randomizedValue (π : ∀ s, FinDist (D.Menu s)) (r : S → A → ℝ) (β : ℝ≥0)
    (hβ : β < 1) : S → ℝ :=
  StationaryEvaluation.value D.gameRow (D.gameProfile π) (D.gameReward r) β hβ

theorem randomizedValue_eq (π : ∀ s, FinDist (D.Menu s)) (r : S → A → ℝ) (β : ℝ≥0)
    (hβ : β < 1) (s : S) :
    D.randomizedValue π r β hβ s =
      (π s).expect (fun b ↦ r s b.1) +
        β * (π s).expect (fun b ↦ D.expectedContinuation (D.randomizedValue π r β hβ) s b.1) := by
  conv_lhs => rw [randomizedValue, ← StationaryEvaluation.step_value]
  exact D.step_game π r β _ s

/-- The value of `r` equals the value of its policy average `s ↦ E_{π s} r(s, ·)`. -/
theorem randomizedValue_eq_stateValue (π : ∀ s, FinDist (D.Menu s)) (r : S → A → ℝ)
    (β : ℝ≥0) (hβ : β < 1) :
    D.randomizedValue π r β hβ = StationaryEvaluation.stateValue D.gameRow (D.gameProfile π) β hβ
      (fun s ↦ (π s).expect (fun b ↦ r s b.1)) := by
  apply StationaryEvaluation.eq_value_of_step_eq
  funext s
  rw [StationaryEvaluation.step_stateReward, transport_game]
  exact (D.randomizedValue_eq π r β hβ s).symm

/-! ### State and state-action occupancy -/

/-- The normalized discounted state occupancy of `π` from the initial law `ν`: the
`ν`-mixture of the discounted visitation distributions. -/
def stateOccupancy (π : ∀ s, FinDist (D.Menu s)) (ν : FinDist S) (β : ℝ≥0) (hβ : β < 1) :
    FinDist S :=
  FinDist.finMixture ν (StationaryEvaluation.occupancy D.gameRow (D.gameProfile π) β hβ)

open scoped Classical in
/-- The normalized discounted state-action occupancy of `π` from `ν`; zero off the menus. -/
def occupancyMeasure (π : ∀ s, FinDist (D.Menu s)) (ν : FinDist S) (β : ℝ≥0) (hβ : β < 1)
    (s : S) (a : A) : ℝ :=
  if h : a ∈ D.feasible s then (D.stateOccupancy π ν β hβ).pmf s * (π s).pmf ⟨a, h⟩ else 0

/-- The occupancy-weighted total of a table `r`, summed over feasible pairs. -/
def pair (x r : S → A → ℝ) : ℝ := ∑ s, ∑ a ∈ D.feasible s, x s a * r s a

/-- The occupancy of a state: the row total of `x` over the feasible menu. -/
def stateMass (x : S → A → ℝ) (s : S) : ℝ := ∑ a ∈ D.feasible s, x s a

/-- **Bellman flow polytope.** Nonnegative weights on feasible pairs, zero off the menus,
whose state totals satisfy the normalized discounted flow equations from `ν`. -/
structure IsOccupancy (ν : FinDist S) (β : ℝ≥0) (x : S → A → ℝ) : Prop where
  nonneg : ∀ s a, 0 ≤ x s a
  offMenu : ∀ s a, a ∉ D.feasible s → x s a = 0
  flow : ∀ t, D.stateMass x t =
    (1 - (β : ℝ)) * ν.pmf t + β * ∑ s, ∑ a ∈ D.feasible s, x s a * D.transitionProb s a t

open scoped Classical in
theorem sum_menu (s : S) (g : D.Menu s → ℝ) :
    ∑ a ∈ D.feasible s, (if h : a ∈ D.feasible s then g ⟨a, h⟩ else 0) = ∑ b : D.Menu s, g b := by
  rw [Finset.sum_dite_of_true (fun _ h ↦ h)]

variable {D} in
/-- Flow equations, tested against an arbitrary state function. -/
theorem IsOccupancy.sum_mass_mul {ν : FinDist S} {β : ℝ≥0} {x : S → A → ℝ}
    (hx : D.IsOccupancy ν β x) (w : S → ℝ) :
    ∑ t, D.stateMass x t * w t = (1 - (β : ℝ)) * ν.expect w +
      β * D.pair x (fun s a ↦ D.expectedContinuation w s a) := by
  simp_rw [hx.flow, add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [FinDist.expect_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [smul_eq_mul]; ring
  · rw [pair, Finset.mul_sum]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_mul, expectedContinuation, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring

variable {D} in
theorem IsOccupancy.stateMass_nonneg {ν : FinDist S} {β : ℝ≥0} {x : S → A → ℝ}
    (hx : D.IsOccupancy ν β x) (s : S) : 0 ≤ D.stateMass x s :=
  Finset.sum_nonneg fun a _ ↦ hx.nonneg s a

theorem stateMass_occupancyMeasure (π : ∀ s, FinDist (D.Menu s)) (ν : FinDist S) (β : ℝ≥0)
    (hβ : β < 1) (s : S) :
    D.stateMass (D.occupancyMeasure π ν β hβ) s = (D.stateOccupancy π ν β hβ).pmf s := by
  classical
  rw [stateMass]
  unfold occupancyMeasure
  rw [D.sum_menu s (fun b ↦ (D.stateOccupancy π ν β hβ).pmf s * (π s).pmf b),
    ← Finset.mul_sum, (π s).sum_one, mul_one]

/-- The occupancy-weighted total of `r` is the state occupancy integral of the policy
average of `r`. -/
theorem pair_occupancyMeasure_eq_expect (π : ∀ s, FinDist (D.Menu s)) (ν : FinDist S)
    (β : ℝ≥0) (hβ : β < 1) (r : S → A → ℝ) :
    D.pair (D.occupancyMeasure π ν β hβ) r =
      (D.stateOccupancy π ν β hβ).expect (fun s ↦ (π s).expect (fun b ↦ r s b.1)) := by
  classical
  rw [pair, FinDist.expect_eq_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have : ∀ a ∈ D.feasible s, D.occupancyMeasure π ν β hβ s a * r s a =
      if h : a ∈ D.feasible s then
        (D.stateOccupancy π ν β hβ).pmf s * ((π s).pmf ⟨a, h⟩ * r s a) else 0 := by
    intro a ha
    simp only [occupancyMeasure, ha, dite_true]
    ring
  rw [Finset.sum_congr rfl this, D.sum_menu s
    (fun b ↦ (D.stateOccupancy π ν β hβ).pmf s * ((π s).pmf b * r s b.1)),
    ← Finset.mul_sum, smul_eq_mul, FinDist.expect_eq_sum]
  simp only [smul_eq_mul]

theorem stateOccupancy_expect (π : ∀ s, FinDist (D.Menu s)) (ν : FinDist S) (β : ℝ≥0)
    (hβ : β < 1) (w : S → ℝ) :
    (D.stateOccupancy π ν β hβ).expect w = (1 - (β : ℝ)) *
      ν.expect (StationaryEvaluation.stateValue D.gameRow (D.gameProfile π) β hβ w) := by
  rw [stateOccupancy, FinDist.expect_finMixture]
  simp_rw [StationaryEvaluation.occupancy_expect_eq_value]
  rw [show (fun s ↦ (1 - (β : ℝ)) *
      StationaryEvaluation.stateValue D.gameRow (D.gameProfile π) β hβ w s) =
      (1 - (β : ℝ)) • StationaryEvaluation.stateValue D.gameRow (D.gameProfile π) β hβ w
      from rfl, FinDist.expect_smul, smul_eq_mul]

/-- **Value is linear in occupancy.** The normalized discounted value of any reward or cost
table under `π` is its occupancy-weighted total. -/
theorem pair_occupancyMeasure (π : ∀ s, FinDist (D.Menu s)) (ν : FinDist S) (β : ℝ≥0)
    (hβ : β < 1) (r : S → A → ℝ) :
    D.pair (D.occupancyMeasure π ν β hβ) r =
      (1 - (β : ℝ)) * ν.expect (D.randomizedValue π r β hβ) := by
  rw [pair_occupancyMeasure_eq_expect, stateOccupancy_expect, randomizedValue_eq_stateValue]

/-- **Policy to occupancy.** The occupancy of every randomized policy lies in the Bellman
flow polytope. -/
theorem isOccupancy_occupancyMeasure (π : ∀ s, FinDist (D.Menu s)) (ν : FinDist S)
    (β : ℝ≥0) (hβ : β < 1) : D.IsOccupancy ν β (D.occupancyMeasure π ν β hβ) := by
  classical
  refine ⟨fun s a ↦ ?_, fun s a ha ↦ by simp [occupancyMeasure, ha], fun t ↦ ?_⟩
  · unfold occupancyMeasure
    split_ifs
    · exact mul_nonneg ((D.stateOccupancy π ν β hβ).nonneg s) ((π s).nonneg _)
    · exact le_rfl
  · set d := D.stateOccupancy π ν β hβ
    set e : S → ℝ := fun y ↦ if y = t then 1 else 0
    -- Flow of the mixed occupancy, tested against the point indicator of `t`.
    have hflow : ∀ w : S → ℝ, d.expect w = (1 - (β : ℝ)) * ν.expect w +
        β * d.expect (StationaryEvaluation.transport D.gameRow (D.gameProfile π) w) := by
      intro w
      simp only [d, stateOccupancy, FinDist.expect_finMixture]
      simp_rw [StationaryEvaluation.occupancy_flow D.gameRow (D.gameProfile π) β hβ _ w]
      rw [show (fun s ↦ (1 - (β : ℝ)) * w s + β *
          (StationaryEvaluation.occupancy D.gameRow (D.gameProfile π) β hβ s).expect
            (StationaryEvaluation.transport D.gameRow (D.gameProfile π) w)) =
          (1 - (β : ℝ)) • w + (β : ℝ) • (fun s ↦
            (StationaryEvaluation.occupancy D.gameRow (D.gameProfile π) β hβ s).expect
              (StationaryEvaluation.transport D.gameRow (D.gameProfile π) w)) from rfl,
        FinDist.expect_add, FinDist.expect_smul, FinDist.expect_smul, smul_eq_mul, smul_eq_mul]
    have hpt : ∀ q : FinDist S, q.expect e = q.pmf t := by
      intro q
      rw [FinDist.expect_eq_sum]
      simp [e, Finset.sum_ite_eq']
    have h := hflow e
    rw [hpt, hpt, FinDist.expect_eq_sum] at h
    rw [D.stateMass_occupancyMeasure, h]
    congr 2
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [transport_game, FinDist.expect_eq_sum, smul_eq_mul, Finset.mul_sum]
    unfold occupancyMeasure
    have : ∀ a ∈ D.feasible s, (if h : a ∈ D.feasible s then d.pmf s * (π s).pmf ⟨a, h⟩
        else 0) * D.transitionProb s a t = if h : a ∈ D.feasible s then
        d.pmf s * ((π s).pmf ⟨a, h⟩ * D.expectedContinuation e s a) else 0 := by
      intro a ha
      simp only [ha, dite_true, expectedContinuation, e, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    rw [Finset.sum_congr rfl this, D.sum_menu s
      (fun b ↦ d.pmf s * ((π s).pmf b * D.expectedContinuation e s b.1))]
    simp only [smul_eq_mul]

/-! ### Occupancy to policy, including zero-occupancy states -/

/-- The policy read off a weighting `x`: normalize the feasible row at every state of
positive mass, and play the fallback randomization `f s` at every state of zero mass. -/
def policyOf (x : S → A → ℝ) (hx : ∀ s a, 0 ≤ x s a) (f : ∀ s, FinDist (D.Menu s)) (s : S) :
    FinDist (D.Menu s) :=
  if h : 0 < D.stateMass x s then
    ⟨fun b ↦ x s b.1 / D.stateMass x s, fun b ↦ div_nonneg (hx s b.1) h.le, by
      rw [← Finset.sum_div, Finset.sum_coe_sort (D.feasible s) (fun a ↦ x s a)]
      exact div_self h.ne'⟩
  else f s

theorem policyOf_pmf_of_pos (x : S → A → ℝ) (hx : ∀ s a, 0 ≤ x s a)
    (f : ∀ s, FinDist (D.Menu s)) {s : S} (h : 0 < D.stateMass x s) (b : D.Menu s) :
    (D.policyOf x hx f s).pmf b = x s b.1 / D.stateMass x s := by
  simp only [policyOf, h, dite_true]

theorem policyOf_of_not_pos (x : S → A → ℝ) (hx : ∀ s a, 0 ≤ x s a)
    (f : ∀ s, FinDist (D.Menu s)) {s : S} (h : ¬ 0 < D.stateMass x s) :
    D.policyOf x hx f s = f s := by
  simp only [policyOf, h, dite_false]

theorem eq_zero_of_stateMass_not_pos {x : S → A → ℝ} (hx : ∀ s a, 0 ≤ x s a) {s : S}
    (h : ¬ 0 < D.stateMass x s) {a : A} (ha : a ∈ D.feasible s) : x s a = 0 := by
  have h0 : D.stateMass x s = 0 :=
    le_antisymm (not_lt.mp h) (Finset.sum_nonneg fun a _ ↦ hx s a)
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦ hx s a)).mp h0 a ha

/-- The read-off policy reproduces the weighting row by row, at every state. -/
theorem stateMass_mul_policyOf (x : S → A → ℝ) (hx : ∀ s a, 0 ≤ x s a)
    (f : ∀ s, FinDist (D.Menu s)) (s : S) (b : D.Menu s) :
    D.stateMass x s * (D.policyOf x hx f s).pmf b = x s b.1 := by
  by_cases h : 0 < D.stateMass x s
  · rw [D.policyOf_pmf_of_pos x hx f h]
    field_simp
  · rw [D.eq_zero_of_stateMass_not_pos hx h b.2,
      show D.stateMass x s = 0 from le_antisymm (not_lt.mp h)
        (Finset.sum_nonneg fun a _ ↦ hx s a), zero_mul]

/-- **Occupancy to policy.** Every point of the Bellman flow polytope is the occupancy of the
policy read off from it, whatever randomization is chosen at zero-occupancy states. -/
theorem occupancyMeasure_policyOf {ν : FinDist S} {β : ℝ≥0} (hβ : β < 1) {x : S → A → ℝ}
    (hx : D.IsOccupancy ν β x) (f : ∀ s, FinDist (D.Menu s)) :
    D.occupancyMeasure (D.policyOf x hx.nonneg f) ν β hβ = x := by
  classical
  set π := D.policyOf x hx.nonneg f
  -- The state masses of `x` solve the flow equations of `π`.
  have hflow : ∀ w : S → ℝ, ∑ s, D.stateMass x s * w s = (1 - (β : ℝ)) * ν.expect w +
      β * ∑ s, D.stateMass x s *
        StationaryEvaluation.transport D.gameRow (D.gameProfile π) w s := by
    intro w
    rw [hx.sum_mass_mul w]
    congr 2
    rw [pair]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [transport_game, FinDist.expect_eq_sum, Finset.mul_sum]
    have : ∀ a ∈ D.feasible s, x s a * D.expectedContinuation w s a =
        if h : a ∈ D.feasible s then
          D.stateMass x s * ((π s).pmf ⟨a, h⟩ * D.expectedContinuation w s a) else 0 := by
      intro a ha
      simp only [ha, dite_true, ← mul_assoc]
      rw [D.stateMass_mul_policyOf x hx.nonneg f s ⟨a, ha⟩]
    rw [Finset.sum_congr rfl this,
      D.sum_menu s (fun b ↦ D.stateMass x s * ((π s).pmf b * D.expectedContinuation w s b.1))]
    simp only [smul_eq_mul]
  -- Uniqueness of the flow solution identifies the state masses with the state occupancy.
  have hmass : ∀ t, D.stateMass x t = (D.stateOccupancy π ν β hβ).pmf t := by
    intro t
    have h := StationaryEvaluation.expect_eq_of_flow D.gameRow (D.gameProfile π) β hβ ν
      (D.stateMass x) hflow (fun y ↦ if y = t then 1 else 0)
    rw [← FinDist.expect_finMixture] at h
    change _ = (D.stateOccupancy π ν β hβ).expect _ at h
    rw [FinDist.expect_eq_sum] at h
    simpa [Finset.sum_ite_eq'] using h
  funext s a
  by_cases ha : a ∈ D.feasible s
  · simp only [occupancyMeasure, ha, dite_true]
    rw [← hmass s]
    exact D.stateMass_mul_policyOf x hx.nonneg f s ⟨a, ha⟩
  · simp only [occupancyMeasure, ha, dite_false]
    exact (hx.offMenu s a ha).symm

/-- **The fiber of the correspondence.** A policy has occupancy `x` exactly when it agrees
with the normalized rows of `x` at every state of positive occupancy. At zero-occupancy
states it is unrestricted. -/
theorem occupancyMeasure_eq_iff {ν : FinDist S} {β : ℝ≥0} (hβ : β < 1) {x : S → A → ℝ}
    (hx : D.IsOccupancy ν β x) (π : ∀ s, FinDist (D.Menu s)) :
    D.occupancyMeasure π ν β hβ = x ↔
      ∀ s, 0 < D.stateMass x s → ∀ b, (π s).pmf b = x s b.1 / D.stateMass x s := by
  constructor
  · rintro rfl s hs b
    rw [D.stateMass_occupancyMeasure] at hs ⊢
    simp only [occupancyMeasure, b.2, dite_true]
    field_simp
  · intro h
    have hπ : D.policyOf x hx.nonneg π = π := by
      funext s
      by_cases hs : 0 < D.stateMass x s
      · ext b
        change (D.policyOf x hx.nonneg π s).pmf b = (π s).pmf b
        rw [D.policyOf_pmf_of_pos x hx.nonneg π hs, h s hs b]
      · exact D.policyOf_of_not_pos x hx.nonneg π hs
    rw [← hπ]
    exact D.occupancyMeasure_policyOf hβ hx π

open scoped Classical in
/-- A feasible point mass at every state. -/
def defaultPolicy (s : S) : FinDist (D.Menu s) :=
  FinDist.pure ⟨(D.feasible_nonempty s).choose, (D.feasible_nonempty s).choose_spec⟩

/-- **Attainable values are the linear image of the flow polytope.** A vector of normalized
discounted reward and resource uses is attained by some randomized stationary policy exactly
when it is attained by some point of the Bellman flow polytope. -/
theorem exists_policy_iff_exists_occupancy {ι : Type*} {ν : FinDist S} {β : ℝ≥0}
    (hβ : β < 1) (r : S → A → ℝ) (c : ι → S → A → ℝ) (z : ℝ) (y : ι → ℝ) :
    (∃ π : ∀ s, FinDist (D.Menu s), (1 - (β : ℝ)) * ν.expect (D.randomizedValue π r β hβ) = z ∧
        ∀ k, (1 - (β : ℝ)) * ν.expect (D.randomizedValue π (c k) β hβ) = y k) ↔
      ∃ x, D.IsOccupancy ν β x ∧ D.pair x r = z ∧ ∀ k, D.pair x (c k) = y k := by
  constructor
  · rintro ⟨π, hz, hy⟩
    refine ⟨D.occupancyMeasure π ν β hβ, D.isOccupancy_occupancyMeasure π ν β hβ, ?_, ?_⟩
    · rw [pair_occupancyMeasure, hz]
    · intro k
      rw [pair_occupancyMeasure, hy k]
  · rintro ⟨x, hx, hz, hy⟩
    refine ⟨D.policyOf x hx.nonneg D.defaultPolicy, ?_, fun k ↦ ?_⟩
    · rw [← pair_occupancyMeasure, D.occupancyMeasure_policyOf hβ hx, hz]
    · rw [← pair_occupancyMeasure, D.occupancyMeasure_policyOf hβ hx, hy k]

/-! ### Primal and dual certificates for resource constraints -/

variable {ι : Type*} [Fintype ι]

/-- The Lagrangian problem: rewards net of priced resource use, same menus and transitions. -/
def lagrangian (c : ι → S → A → ℝ) (p : ι → ℝ) : FiniteMarkovDecisionProblem S A :=
  D.replaceReward fun s a ↦ D.reward s a - ∑ k, p k * c k s a

/-- The dual objective of a price vector `p` and table `v` for budgets `b`. -/
def dualBound (ν : FinDist S) (β : ℝ≥0) (b p : ι → ℝ) (v : S → ℝ) : ℝ :=
  (1 - (β : ℝ)) * ν.expect v + ∑ k, p k * b k

/-- Bellman slack of the Lagrangian problem at `v`: the negated canonical recentered reward. -/
def slack (β : ℝ≥0) (c : ι → S → A → ℝ) (p : ι → ℝ) (v : S → ℝ) (s : S) (a : A) : ℝ :=
  -((D.lagrangian c p).recenter β v).reward s a

theorem slack_eq (β : ℝ≥0) (c : ι → S → A → ℝ) (p : ι → ℝ) (v : S → ℝ) (s : S) (a : A) :
    D.slack β c p v s a =
      v s - D.reward s a + ∑ k, p k * c k s a - β * D.expectedContinuation v s a := by
  change -((D.reward s a - ∑ k, p k * c k s a) + (β : ℝ) * D.expectedContinuation v s a - v s) = _
  ring

theorem pair_add (x r q : S → A → ℝ) :
    D.pair x (fun s a ↦ r s a + q s a) = D.pair x r + D.pair x q := by
  simp only [pair, mul_add, Finset.sum_add_distrib]

theorem pair_sub (x r q : S → A → ℝ) :
    D.pair x (fun s a ↦ r s a - q s a) = D.pair x r - D.pair x q := by
  simp only [pair, mul_sub, Finset.sum_sub_distrib]

theorem pair_const_mul (x r : S → A → ℝ) (m : ℝ) :
    D.pair x (fun s a ↦ m * r s a) = m * D.pair x r := by
  simp only [pair, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

theorem pair_sum_mul (x : S → A → ℝ) (c : ι → S → A → ℝ) (p : ι → ℝ) :
    D.pair x (fun s a ↦ ∑ k, p k * c k s a) = ∑ k, p k * D.pair x (c k) := by
  simp only [pair, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

theorem pair_stateFun (x : S → A → ℝ) (v : S → ℝ) :
    D.pair x (fun s _ ↦ v s) = ∑ s, D.stateMass x s * v s := by
  simp only [pair, stateMass, Finset.sum_mul]

/-- **Exact duality-gap ledger.** For every point of the flow polytope and every price vector
and table, the gap between the dual objective and the primal objective is the
occupancy-weighted Bellman slack plus the priced budget slack. No sign is assumed. -/
theorem dualBound_sub_pair_eq {ν : FinDist S} {β : ℝ≥0} {x : S → A → ℝ}
    (hx : D.IsOccupancy ν β x) (c : ι → S → A → ℝ) (b p : ι → ℝ) (v : S → ℝ) :
    dualBound ν β b p v - D.pair x D.reward =
      D.pair x (D.slack β c p v) + ∑ k, p k * (b k - D.pair x (c k)) := by
  have hs : D.slack β c p v = fun s a ↦
      ((v s - D.reward s a) + ∑ k, p k * c k s a) - β * D.expectedContinuation v s a :=
    funext fun s ↦ funext fun a ↦ D.slack_eq β c p v s a
  rw [hs, pair_sub, pair_add, pair_sub, pair_sum_mul, pair_const_mul, pair_stateFun,
    hx.sum_mass_mul v, dualBound]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

/-- Dual feasibility: nonnegative prices and nonnegative Lagrangian Bellman slack on every
feasible pair. -/
def DualFeasible (β : ℝ≥0) (c : ι → S → A → ℝ) (p : ι → ℝ) (v : S → ℝ) : Prop :=
  (∀ k, 0 ≤ p k) ∧ ∀ s, ∀ a ∈ D.feasible s, 0 ≤ D.slack β c p v s a

/-- Primal feasibility: a point of the flow polytope within every budget. -/
def PrimalFeasible (ν : FinDist S) (β : ℝ≥0) (c : ι → S → A → ℝ) (b : ι → ℝ)
    (x : S → A → ℝ) : Prop :=
  D.IsOccupancy ν β x ∧ ∀ k, D.pair x (c k) ≤ b k

theorem pair_slack_nonneg {ν : FinDist S} {β : ℝ≥0} {x : S → A → ℝ} (hx : D.IsOccupancy ν β x)
    {c : ι → S → A → ℝ} {p : ι → ℝ} {v : S → ℝ} (hd : D.DualFeasible β c p v) :
    0 ≤ D.pair x (D.slack β c p v) :=
  Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun a ha ↦
    mul_nonneg (hx.nonneg s a) (hd.2 s a ha)

theorem budget_slack_nonneg {ν : FinDist S} {β : ℝ≥0} {c : ι → S → A → ℝ} {b p : ι → ℝ}
    {x : S → A → ℝ} (hx : D.PrimalFeasible ν β c b x) {v : S → ℝ}
    (hd : D.DualFeasible β c p v) : 0 ≤ ∑ k, p k * (b k - D.pair x (c k)) :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (hd.1 k) (sub_nonneg.mpr (hx.2 k))

/-- **Weak duality.** Every dual certificate bounds the primal objective of every primal
feasible point. -/
theorem pair_le_dualBound {ν : FinDist S} {β : ℝ≥0} {c : ι → S → A → ℝ} {b p : ι → ℝ}
    {x : S → A → ℝ} (hx : D.PrimalFeasible ν β c b x) {v : S → ℝ}
    (hd : D.DualFeasible β c p v) : D.pair x D.reward ≤ dualBound ν β b p v := by
  have h := D.dualBound_sub_pair_eq hx.1 c b p v
  have h1 := D.pair_slack_nonneg hx.1 hd
  have h2 := D.budget_slack_nonneg hx hd
  linarith

/-- Complementary slackness of a primal point and a dual certificate. -/
def ComplementarySlack (β : ℝ≥0) (c : ι → S → A → ℝ) (b p : ι → ℝ) (v : S → ℝ)
    (x : S → A → ℝ) : Prop :=
  (∀ s, ∀ a ∈ D.feasible s, x s a * D.slack β c p v s a = 0) ∧
    ∀ k, p k * (b k - D.pair x (c k)) = 0

/-- **Zero gap is exactly complementary slackness.** -/
theorem pair_eq_dualBound_iff {ν : FinDist S} {β : ℝ≥0} {c : ι → S → A → ℝ} {b p : ι → ℝ}
    {x : S → A → ℝ} (hx : D.PrimalFeasible ν β c b x) {v : S → ℝ}
    (hd : D.DualFeasible β c p v) :
    D.pair x D.reward = dualBound ν β b p v ↔ D.ComplementarySlack β c b p v x := by
  have h := D.dualBound_sub_pair_eq hx.1 c b p v
  have h1 := D.pair_slack_nonneg hx.1 hd
  have h2 := D.budget_slack_nonneg hx hd
  have hterm : ∀ s, 0 ≤ ∑ a ∈ D.feasible s, x s a * D.slack β c p v s a := fun s ↦
    Finset.sum_nonneg fun a ha ↦ mul_nonneg (hx.1.nonneg s a) (hd.2 s a ha)
  constructor
  · intro heq
    have hz1 : D.pair x (D.slack β c p v) = 0 := by linarith
    have hz2 : ∑ k, p k * (b k - D.pair x (c k)) = 0 := by linarith
    refine ⟨fun s a ha ↦ ?_, fun k ↦ ?_⟩
    · have hs := (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ hterm s).mp hz1 s
        (Finset.mem_univ s)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun a ha ↦
        mul_nonneg (hx.1.nonneg s a) (hd.2 s a ha)).mp hs a ha
    · exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        mul_nonneg (hd.1 k) (sub_nonneg.mpr (hx.2 k))).mp hz2 k (Finset.mem_univ k)
  · rintro ⟨hcs1, hcs2⟩
    have hz1 : D.pair x (D.slack β c p v) = 0 :=
      Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun a ha ↦ hcs1 s a ha
    have hz2 : ∑ k, p k * (b k - D.pair x (c k)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ hcs2 k
    linarith

/-- **Optimality certificate.** A primal feasible point with a complementary dual
certificate maximizes the primal objective over the whole primal feasible set, and its value
equals the dual objective. -/
theorem pair_le_of_certificate {ν : FinDist S} {β : ℝ≥0} {c : ι → S → A → ℝ} {b p : ι → ℝ}
    {xstar : S → A → ℝ} (hx : D.PrimalFeasible ν β c b xstar) {v : S → ℝ}
    (hd : D.DualFeasible β c p v) (hcs : D.ComplementarySlack β c b p v xstar)
    {x : S → A → ℝ} (hx' : D.PrimalFeasible ν β c b x) :
    D.pair x D.reward ≤ D.pair xstar D.reward := by
  rw [(D.pair_eq_dualBound_iff hx hd).mpr hcs]
  exact D.pair_le_dualBound hx' hd

/-- **Optimal randomized policy from a certificate.** The policy read off a certified primal
point, with any randomization at its zero-occupancy states, meets every budget and attains
the largest normalized discounted reward among all randomized stationary policies that meet
every budget. -/
theorem policyOf_optimal_of_certificate {ν : FinDist S} {β : ℝ≥0} (hβ : β < 1)
    {c : ι → S → A → ℝ} {b p : ι → ℝ} {xstar : S → A → ℝ}
    (hx : D.PrimalFeasible ν β c b xstar) {v : S → ℝ} (hd : D.DualFeasible β c p v)
    (hcs : D.ComplementarySlack β c b p v xstar) (f : ∀ s, FinDist (D.Menu s)) :
    (∀ k, (1 - (β : ℝ)) *
        ν.expect (D.randomizedValue (D.policyOf xstar hx.1.nonneg f) (c k) β hβ) ≤ b k) ∧
      ∀ π : ∀ s, FinDist (D.Menu s),
        (∀ k, (1 - (β : ℝ)) * ν.expect (D.randomizedValue π (c k) β hβ) ≤ b k) →
          (1 - (β : ℝ)) * ν.expect (D.randomizedValue π D.reward β hβ) ≤
            (1 - (β : ℝ)) *
              ν.expect (D.randomizedValue (D.policyOf xstar hx.1.nonneg f) D.reward β hβ) := by
  refine ⟨fun k ↦ ?_, fun π hπ ↦ ?_⟩
  · rw [← pair_occupancyMeasure, D.occupancyMeasure_policyOf hβ hx.1]
    exact hx.2 k
  · rw [← pair_occupancyMeasure, ← pair_occupancyMeasure, D.occupancyMeasure_policyOf hβ hx.1]
    refine D.pair_le_of_certificate hx hd hcs ⟨D.isOccupancy_occupancyMeasure π ν β hβ,
      fun k ↦ ?_⟩
    rw [pair_occupancyMeasure]
    exact hπ k

/-- With the optimal value table of the Lagrangian problem, every nonnegative price vector
is a dual certificate: the Lagrangian Bellman slack is the negated canonical residual
reward, which is nonpositive on every menu. -/
theorem dualFeasible_lagrangian_optimalValue (β : ℝ≥0) (hβ : β < 1) (c : ι → S → A → ℝ)
    {p : ι → ℝ} (hp : ∀ k, 0 ≤ p k) :
    D.DualFeasible β c p ((D.lagrangian c p).optimalValue β hβ) := by
  refine ⟨hp, fun s a ha ↦ ?_⟩
  have h := (D.lagrangian c p).canonicalResidualReward_nonpos β hβ s
    (show a ∈ (D.lagrangian c p).feasible s from ha)
  change 0 ≤ -(D.lagrangian c p).canonicalResidualReward β hβ s a
  linarith

/-- **Multiplier-only bound.** For every nonnegative price vector, every randomized
stationary policy that meets the budgets earns at most the normalized optimal value of the
Lagrangian problem plus the priced budgets. -/
theorem value_le_lagrangianBound {ν : FinDist S} {β : ℝ≥0} (hβ : β < 1) (c : ι → S → A → ℝ)
    (b : ι → ℝ) {p : ι → ℝ} (hp : ∀ k, 0 ≤ p k) (π : ∀ s, FinDist (D.Menu s))
    (hπ : ∀ k, (1 - (β : ℝ)) * ν.expect (D.randomizedValue π (c k) β hβ) ≤ b k) :
    (1 - (β : ℝ)) * ν.expect (D.randomizedValue π D.reward β hβ) ≤
      (1 - (β : ℝ)) * ν.expect ((D.lagrangian c p).optimalValue β hβ) + ∑ k, p k * b k := by
  rw [← pair_occupancyMeasure]
  refine D.pair_le_dualBound ⟨D.isOccupancy_occupancyMeasure π ν β hβ, fun k ↦ ?_⟩
    (D.dualFeasible_lagrangian_optimalValue β hβ c hp)
  rw [pair_occupancyMeasure]
  exact hπ k

end MathEconLib.DynamicProgramming.FiniteMarkovDecisionProblem
