import MathEconLib.ContractTheory.RedundantSignal
import MathEconLib.Probability.FinDist.StationaryEnergy

open MathEconLib.Probability MathEconLib.Decision

namespace MathEconLib.ContractTheory.HiddenAction

variable {A X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (P : A → FinDist X) (Q : X → FinDist Y)
    {u : ℝ → ℝ} {I : Set ℝ} {w : X × Y → ℝ} {t : X → ℝ}

/-- Agreement only at outputs reached under at least one effort preserves all effort utilities. -/
theorem audit1961_agentUtility_jointSignal_support (c : A → ℝ)
    (ht : ∀ a x, x ∈ (P a).support →
      IsCertaintyEquivalent u I (Q x) (w ∘ Prod.mk x) (t x)) :
    agentUtility P u c t = agentUtility (jointSignal P Q) u c w := by
  funext a
  rw [agentUtility, agentUtility, expect_jointSignal]
  exact congrArg (· - c a) ((P a).expect_congr_of_support (fun x hx ↦ (ht a x hx).2))

end MathEconLib.ContractTheory.HiddenAction

#print axioms MathEconLib.Probability.FinDist.expect_congr_of_support
#print axioms MathEconLib.Probability.FinDist.poisson_variance_eq
#print axioms MathEconLib.ContractTheory.HiddenAction.audit1961_agentUtility_jointSignal_support
