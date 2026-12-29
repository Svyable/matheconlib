/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.GameTheory.Stochastic.Payoffs
public import MathEconLib.GameTheory.Strategic.StochasticContinuation

/-!
# Stationary profiles in the public-history interface

A held compatibility example for Gabriel's suggestion in MEL #991
(issue comment 8195677606). It checks the exact UG2 source at
eaeee1cf7701e72ae02e824d634ba9c1595a36a0, #578 at
3cc3e90da08b7aa64bdbcf91dc3d5a615c527863, and UG3 Payoffs at
0b8747cac638d009a57182fdcd1ae403c8ef9633.
UG2 owns the eventual embedding; this example is not a competing public core API.
The continuation is a supplied state function. The one-shot inequality evaluates a single
current move followed by that function, not the future stream of the deviator.
The separate #1023 stationary policy-value theorem is unchanged. 
-/

@[expose] public noncomputable section

open MathEconLib.Probability MathEconLib.GameTheory

namespace MathEconLib.Examples.GameTheory.StationaryProfileBridge

open Stochastic

variable {S : Type*} [Fintype S]
variable {A : S → Fin 2 → Type*} [∀ s i, Fintype (A s i)]

omit [Fintype S] in
/-- At any public history, use the specified distribution at the current state. -/
def stationaryProfile (σ : ∀ s, StrategicGame.FiniteMixedStrategy (A s)) : Profile A :=
  fun i _ s ↦ σ s i

omit [Fintype S] in
/-- The embedding fixes every history, including those of probability zero. -/
theorem stationary_apply (σ : ∀ s, StrategicGame.FiniteMixedStrategy (A s))
    (i : Fin 2) (h : History A) (s : S) :
    stationaryProfile σ i h s = σ s i := rfl

omit [Fintype S] in
/-- The actual UG2 joint law is the stationary finite product of #578. -/
theorem jointLaw_stationary (σ : ∀ s, StrategicGame.FiniteMixedStrategy (A s))
    (h : History A) (s : S) :
    jointLaw (stationaryProfile σ) h s = FinDist.productD (σ s) := rfl

/-- The action-conditioned successor-state mixture agrees with #578, at every history. -/
theorem mixedRow_stationary (G : Game A) (σ : ∀ s, StrategicGame.FiniteMixedStrategy (A s))
    (h : History A) (s : S) :
    FinDist.finMixture (jointLaw (stationaryProfile σ) h s) (G.transition s) =
      StrategicGame.mixedTransitionRow G.transition σ s := rfl

/-- The actual stage reward plus a supplied discounted continuation has the #578 row formula.
The algebraic identity allows arbitrary real discount. -/
theorem discounted_stationary (G : Game A)
    (σ : ∀ s, StrategicGame.FiniteMixedStrategy (A s))
    (h : History A) (s : S) (i : Fin 2) (β : ℝ) (v : S → ℝ) :
    (jointLaw (stationaryProfile σ) h s).expect
      (fun a ↦ (G.stageGame s).payoff i a + β * (G.transition s a).expect v) =
    (jointLaw (stationaryProfile σ) h s).expect ((G.stageGame s).payoff i) +
      β * (StrategicGame.mixedTransitionRow G.transition σ s).expect v := by
  simp only [jointLaw_stationary]
  exact StrategicGame.expect_discountedContinuation G.transition σ
    (fun s ↦ (G.stageGame s).payoff i) s β v

/-- The actual UG3 expected stage reward is independent of preceding public history
for an embedded stationary profile. -/
theorem stage_stationary_history (G : Game A)
    (σ : ∀ s, StrategicGame.FiniteMixedStrategy (A s)) (i : Fin 2)
    (t : ℕ) (h₁ h₂ : History A) (s : S) :
    G.stage (stationaryProfile σ) i t h₁ s = G.stage (stationaryProfile σ) i t h₂ s := by
  induction t generalizing h₁ h₂ s with
  | zero => simp only [Game.stage, jointLaw_stationary]
  | succ t ih =>
      simp only [Game.stage, jointLaw_stationary]
      apply congrArg (FinDist.productD (σ s)).expect
      funext a
      apply congrArg (G.transition s a).expect
      funext s'
      exact ih (⟨s, a⟩ :: h₁) (⟨s, a⟩ :: h₂) s'

/-- The actual next-date expected reward stream obeys the #578 stationary row recursion. -/
theorem stage_stationary_succ (G : Game A)
    (σ : ∀ s, StrategicGame.FiniteMixedStrategy (A s)) (i : Fin 2)
    (t : ℕ) (h : History A) (s : S) :
    G.stage (stationaryProfile σ) i (t + 1) h s =
      (StrategicGame.mixedTransitionRow G.transition σ s).expect
        (fun s' ↦ G.stage (stationaryProfile σ) i t [] s') := by
  rw [Game.stage, StrategicGame.expect_mixedTransitionRow, jointLaw_stationary]
  apply congrArg (FinDist.productD (σ s)).expect
  funext a
  apply congrArg (G.transition s a).expect
  funext s'
  exact stage_stationary_history G σ i t (⟨s, a⟩ :: h) [] s'

omit [Fintype S] in
/-- A behavioral replacement's current joint law agrees with a statewise update of the
stationary mixed laws, independently of its choices at other histories. -/
theorem jointLaw_update (σ : ∀ s, StrategicGame.FiniteMixedStrategy (A s))
    (i : Fin 2) (ρ : Strategy A i) (h : History A) (s : S) :
    jointLaw (Function.update (stationaryProfile σ) i ρ) h s =
      FinDist.productD (Function.update (σ s) i (ρ h s)) := by
  unfold jointLaw
  apply congrArg FinDist.productD
  funext j
  by_cases hji : j = i
  · subst j
    simp
  · simp [Function.update_of_ne hji, stationaryProfile]

/-- One-shot certificate: if each statewise unilateral current mixed action, followed
by the supplied continuation, is worth at most that continuation plus epsilon, then
no behavioral replacement can exceed this local bound at any history.
No claim about the infinite discounted sum of a deviating strategy is made. -/
theorem oneShot_le (G : Game A)
    (σ : ∀ s, StrategicGame.FiniteMixedStrategy (A s))
    (i : Fin 2) (β ε : ℝ) (v : S → ℝ)
    (hcert : ∀ (s : S) (μ : FinDist (A s i)),
      (FinDist.productD (Function.update (σ s) i μ)).expect
        (fun a ↦ (G.stageGame s).payoff i a + β * (G.transition s a).expect v)
          ≤ v s + ε)
    (ρ : Strategy A i) (h : History A) (s : S) :
    (jointLaw (Function.update (stationaryProfile σ) i ρ) h s).expect
      (fun a ↦ (G.stageGame s).payoff i a + β * (G.transition s a).expect v)
      ≤ v s + ε := by
  rw [jointLaw_update]
  exact hcert s (ρ h s)

/-- The statewise local certificate is necessary too: stationary behavioral replacements
realize every candidate mixed current action. -/
theorem oneShot_iff (G : Game A)
    (σ : ∀ s, StrategicGame.FiniteMixedStrategy (A s))
    (i : Fin 2) (β ε : ℝ) (v : S → ℝ) :
    (∀ (s : S) (μ : FinDist (A s i)),
      (FinDist.productD (Function.update (σ s) i μ)).expect
        (fun a ↦ (G.stageGame s).payoff i a + β * (G.transition s a).expect v)
          ≤ v s + ε) ↔
    (∀ (ρ : Strategy A i) (h : History A) (s : S),
      (jointLaw (Function.update (stationaryProfile σ) i ρ) h s).expect
        (fun a ↦ (G.stageGame s).payoff i a + β * (G.transition s a).expect v)
          ≤ v s + ε) := by
  classical
  constructor
  · intro H ρ h s
    exact oneShot_le G σ i β ε v H ρ h s
  · intro H s μ
    let τ : ∀ s', FinDist (A s' i) :=
      Function.update (fun s' ↦ σ s' i) s μ
    have hh := H (fun _ s' ↦ τ s') [] s
    rw [jointLaw_update] at hh
    simpa [τ] using hh

end MathEconLib.Examples.GameTheory.StationaryProfileBridge
