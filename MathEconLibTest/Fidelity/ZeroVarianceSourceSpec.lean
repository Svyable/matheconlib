/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.ZeroVariance
public import MathEconLibTest.Fidelity.PoissonSourceSpec

/-!
# Frozen source tests for the definitions under the zero long-run variance criterion

The frozen half of a fidelity ledger in the style of the Golden Library verification
method (Anthropic and David Jordan, December 2026), committed before the bodies of the
new definitions in `MathEconLib.Probability.FinDist.ZeroVariance` were read. The
definitions shared with the Poisson criterion (`FinDist`, `pure`, `expect`,
`finMixture`, stationarity and the Poisson equation) are already ledgered in
`PoissonSourceSpec`/`PoissonLedger` and are reused, not retested.

Sources.
* [MT] S. Meyn and R. L. Tweedie, *Markov Chains and Stochastic Stability*, 2nd ed.,
  Cambridge University Press, 2009, §17.4–17.5: for a solution `ĝ` of the Poisson
  equation the asymptotic variance is the stationary variance of the martingale
  increment, `γ² = E_π[(ĝ(Φ₁) - Pĝ(Φ₀))²] = π(ĝ² - (Pĝ)²)`.
* [Go] M. I. Gordin, *The central limit theorem for stationary processes*, Soviet
  Math. Dokl. 10 (1969), 1174–1176: the martingale approximation behind that formula.
* [Bg] C. Berge, *Graphs and Hypergraphs*, North-Holland, 1973: a function on the arcs of
  a digraph is a potential difference (a tension) exactly when its sum around every
  cycle is zero. Here the charge of a step is the centred reward at the state left.
-/

@[expose] public section

namespace MathEconLib.Probability.FinDist.Fidelity

/-- `P` moves from `a` to `b` with positive probability. -/
def Step (P : S → FinDist S) (a b : S) : Prop := 0 < (P a).pmf b

/-- [Bg] A walk from `i` through positive-probability steps `l`, as a list of the states
after `i`; it ends at the last state and is charged at every state it leaves. -/
def srcEnd (i : S) (l : List S) : S := (i :: l).getLast (List.cons_ne_nil _ _)

def srcCharge (c : S → ℝ) (i : S) (l : List S) : ℝ := ((i :: l).dropLast.map c).sum

/-- Half of the mass on each of states `0` and `1`, none on state `2`. -/
noncomputable def zvHalf : FinDist S :=
  ⟨![1 / 2, 1 / 2, 0], fun i ↦ by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩

/-- The three-cycle `0 → 1 → 2 → 0`. -/
noncomputable def zvCycle : S → FinDist S := fun i ↦ FinDist.pure (i + 1)

/-- States `0` and `2` swap; state `1` is absorbing. -/
noncomputable def zvSwap : S → FinDist S := ![FinDist.pure 2, FinDist.pure 1, FinDist.pure 0]

/-! ### The one-step and long-run variances -/

/-- [MT, §17.4] The conditional variance of the martingale increment `v(Φ₁) - Pv(Φ₀)`
from state `i`: `∑ⱼ P(i, j) (v(j) - Pv(i))²`. It also equals `P(v²)(i) - (Pv(i))²`, and
adding a constant to `v` leaves it unchanged. From the half law, `v = (0, 1, 7)` has
increment variance `1/4`. -/
structure StepVarianceSpec (Sv : (S → FinDist S) → (S → ℝ) → S → ℝ) : Prop where
  formula : ∀ P v i, Sv P v i = ∑ j, (P i).pmf j * (v j - ∑ k, (P i).pmf k * v k) ^ 2
  moments : ∀ P v i, Sv P v i = ∑ j, (P i).pmf j * v j ^ 2 - (∑ j, (P i).pmf j * v j) ^ 2
  shift : ∀ P v (c : ℝ) i, Sv P (fun j ↦ v j + c) i = Sv P v i
  witness : Sv (fun _ ↦ zvHalf) ![0, 1, 7] 0 = 1 / 4

/-- [MT, §17.4–17.5] The asymptotic variance is the `μ`-average of the increment variance,
`γ² = ∑ᵢ μ(i) ∑ⱼ P(i, j) (v(j) - Pv(i))²`. A chain whose every state is absorbing has
zero increment variance; the half law against `(0, 1, 7)` gives `1/4`. -/
structure LongRunVarianceSpec (Lv : FinDist S → (S → FinDist S) → (S → ℝ) → ℝ) : Prop where
  formula : ∀ μ P v, Lv μ P v =
    ∑ i, μ.pmf i * ∑ j, (P i).pmf j * (v j - ∑ k, (P i).pmf k * v k) ^ 2
  absorbing : ∀ μ v, Lv μ FinDist.pure v = 0
  witness : Lv zvHalf (fun _ ↦ zvHalf) ![0, 1, 7] = 1 / 4

/-! ### Walks and circulation -/

/-- [Bg] `W P c i j t`: some walk from `i` through positive-probability steps ends at `j`
with total charge `t`, charged at every state it leaves. The empty walk stays at `i` with
charge zero; on the three-cycle with charges `(1, 2, 3)` the round trip from `0` is
charged `6`. -/
structure SupportWalkSpec (W : (S → FinDist S) → (S → ℝ) → S → S → ℝ → Prop) : Prop where
  formula : ∀ P c i j t, W P c i j t ↔
    ∃ l : List S, List.IsChain (Step P) (i :: l) ∧ srcEnd i l = j ∧ srcCharge c i l = t
  stay : ∀ P c i, W P c i i 0
  witness : W zvCycle ![1, 2, 3] 0 0 6

/-- [Bg] Zero circulation through the support of `μ`: every closed walk from a state
charged by `μ` has total charge zero. On the uniform three-cycle the charges `(1, -1, 0)`
are a potential difference and circulate to zero; the charges `(1, 0, 0)` do not. With
`μ` the point mass on the absorbing state `1` of `zvSwap`, the charged swap cycle
`0 ↔ 2` is off the support and does not count. -/
structure ZeroCirculationSpec (Z : FinDist S → (S → FinDist S) → (S → ℝ) → Prop) : Prop where
  formula : ∀ μ P c, Z μ P c ↔ ∀ i, 0 < μ.pmf i → ∀ l : List S,
    List.IsChain (Step P) (i :: l) → srcEnd i l = i → srcCharge c i l = 0
  cycle_balanced : Z FinDist.uniform zvCycle ![1, -1, 0]
  cycle_charged : ¬ Z FinDist.uniform zvCycle ![1, 0, 0]
  off_support : Z (FinDist.pure 1) zvSwap ![5, 0, 0]

end MathEconLib.Probability.FinDist.Fidelity

end
