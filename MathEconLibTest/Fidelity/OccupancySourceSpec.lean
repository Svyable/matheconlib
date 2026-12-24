/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.DynamicProgramming.ConstrainedOccupancy
public import Mathlib.Data.Fin.VecNotation

/-!
# Frozen source tests for the definitions under the constrained-occupancy theorems

The frozen half of a fidelity ledger in the style of the Golden Library verification
method (Anthropic and David Jordan, December 2026). The tests below were derived from
the textbook sources and committed before the bodies of the definitions in
`MathEconLib.DynamicProgramming.ConstrainedOccupancy` were read. Each test is stated
against an arbitrary *candidate* of the right type; the library definitions are
checked against them, and planted wrong definitions are shown to fail them, in
`OccupancyLedger.lean`.

Before freezing, only declaration signatures and the fields of
`FiniteMarkovDecisionProblem` were read. Policies are written here as laws on the
subtype of feasible actions `↥(D.feasible s)`; if the library's menu type is not that
subtype, the ledger will not typecheck against these tests, which is itself a finding.

Sources.
* [Pu] M. L. Puterman, *Markov Decision Processes*, Wiley, 1994: §6.1 (the
  evaluation equation `v = r_π + β P_π v` of a stationary randomized policy) and §6.9
  (the linear program and its dual).
* [Al] E. Altman, *Constrained Markov Decision Processes*, Chapman & Hall, 1999,
  Ch. 3: the normalized discounted occupation measure
  `f(y, a) = (1 - β) ∑ₜ βᵗ P(Xₜ = y, Aₜ = a)` on the feasible pairs `K`, the flow
  polytope `Q_ν(β)`, the policy read off a point of `Q_ν(β)` by normalizing its rows,
  the Lagrangian `r - ∑ᵢ pᵢ cᵢ`, and the dual program. Derman (1970) introduced
  occupation measures.
* [BT] D. Bertsimas and J. N. Tsitsiklis, *Introduction to Linear Optimization*,
  Athena, 1997, §4.3–4.5: weak duality and complementary slackness.
-/

@[expose] public section

namespace MathEconLib.DynamicProgramming.Fidelity.Occupancy

open MathEconLib.Probability NNReal

/-- Two states and two actions: the smallest size where every test is nondegenerate. -/
abbrev S := Fin 2

abbrev A := Fin 2

abbrev FMDP := FiniteMarkovDecisionProblem S A

/-- [Al, Ch. 3] A stationary randomized policy picks a law on the feasible actions. -/
abbrev Pol (D : FMDP) := ∀ s, FinDist (D.feasible s)

/-- Masses supported on the feasible pairs `K` of [Al, Ch. 3]. -/
def OnMenu (D : FMDP) (x : S → A → ℝ) : Prop := ∀ s a, a ∉ D.feasible s → x s a = 0

/-- [Al, Ch. 3] The flow equations of `Q_ν(β)`:
`∑ₐ x(y, a) = (1 - β) ν(y) + β ∑_{s,a} P(y | s, a) x(s, a)`. -/
def Flow (D : FMDP) (ν : FinDist S) (β : ℝ≥0) (x : S → A → ℝ) : Prop :=
  ∀ y, ∑ a ∈ D.feasible y, x y a =
    (1 - (β : ℝ)) * ν.pmf y + β * ∑ s, ∑ a ∈ D.feasible s, x s a * D.transitionProb s a y

/-! ### A test problem

State `0` offers both actions: action `0` stays at `0` with reward `0`, action `1` moves
to `1` with reward `1`. State `1` offers only action `0`, with reward `2`, and returns to
`0` or stays with probability one half each. The test policy randomizes uniformly. -/

/-- The test problem. -/
noncomputable def testD : FMDP where
  feasible s := if s = 0 then Finset.univ else {0}
  feasible_nonempty s := by split_ifs <;> simp
  reward := ![![0, 1], ![2, 0]]
  transitionProb := ![![![1, 0], ![0, 1]], ![![1 / 2, 1 / 2], ![1 / 2, 1 / 2]]]
  transitionProb_nonneg s a s' := by fin_cases s <;> fin_cases a <;> fin_cases s' <;> norm_num
  transitionProb_sum s a := by fin_cases s <;> fin_cases a <;> norm_num [Fin.sum_univ_two]

/-- The uniform policy on each menu. -/
noncomputable def testπ : Pol testD := fun s ↦
  haveI : Nonempty (testD.feasible s) := (testD.feasible_nonempty s).coe_sort
  FinDist.uniform

/-- One cost, the funding indicator `c(0, 1) = 1`. -/
def testCost : Fin 1 → S → A → ℝ := fun _ ↦ ![![0, 1], ![0, 0]]

/-! ### Values and occupancies -/

/-- [Pu, §6.1] The discounted value of a stationary randomized policy solves
`v(s) = ∑ₐ π(a | s) (r(s, a) + β ∑ⱼ p(j | s, a) v(j))`, which determines it for
`β < 1`. A constant reward `c` is worth `c / (1 - β)`. On the test problem with
`β = 1/2` the uniform policy is worth `(7/4, 13/4)`. -/
structure ValueSpec
    (V : ∀ D : FMDP, Pol D → (S → A → ℝ) → ∀ β : ℝ≥0, β < 1 → S → ℝ) : Prop where
  bellman : ∀ D π r β hβ s, V D π r β hβ s =
    ∑ m : D.feasible s, (π s).pmf m *
      (r s m + β * ∑ j, D.transitionProb s m j * V D π r β hβ j)
  constant : ∀ D π (c : ℝ) β hβ s, V D π (fun _ _ ↦ c) β hβ s = c / (1 - (β : ℝ))
  witness : ∀ hβ : (1 / 2 : ℝ≥0) < 1, V testD testπ testD.reward (1 / 2) hβ = ![7 / 4, 13 / 4]

/-- [Al, Ch. 3] The normalized discounted state occupancy `d = (1 - β) ∑ₜ βᵗ ν P_πᵗ`
solves `d(y) = (1 - β) ν(y) + β ∑ₛ d(s) ∑ₐ π(a | s) p(y | s, a)`. With `β = 0` it is the
initial law. On the test problem from state `0` with `β = 1/2` it is `(3/4, 1/4)`. -/
structure StateOccSpec
    (d : ∀ D : FMDP, Pol D → FinDist S → ∀ β : ℝ≥0, β < 1 → FinDist S) : Prop where
  flow : ∀ D π ν β hβ y, (d D π ν β hβ).pmf y = (1 - (β : ℝ)) * ν.pmf y +
    β * ∑ s, (d D π ν β hβ).pmf s * ∑ m : D.feasible s, (π s).pmf m * D.transitionProb s m y
  myopic : ∀ D π ν (h0 : (0 : ℝ≥0) < 1), d D π ν 0 h0 = ν
  witness : ∀ hβ : (1 / 2 : ℝ≥0) < 1,
    (d testD testπ (FinDist.pure 0) (1 / 2) hβ).pmf = ![3 / 4, 1 / 4]

/-- [Al, Ch. 3] The state-action occupation measure `f(s, a) = d(s) π(a | s)` lives on
the feasible pairs, factors as state mass times policy, and satisfies the flow
equations. On the test problem from state `0` with `β = 1/2` it is
`f = ((3/8, 3/8), (1/4, 0))`. -/
structure OccSpec
    (O : ∀ D : FMDP, Pol D → FinDist S → ∀ β : ℝ≥0, β < 1 → S → A → ℝ) : Prop where
  on_menu : ∀ D π ν β hβ, OnMenu D (O D π ν β hβ)
  factor : ∀ D π ν β hβ s (m : D.feasible s),
    O D π ν β hβ s m = (∑ a ∈ D.feasible s, O D π ν β hβ s a) * (π s).pmf m
  flow : ∀ D π ν β hβ, Flow D ν β (O D π ν β hβ)
  witness : ∀ hβ : (1 / 2 : ℝ≥0) < 1,
    O testD testπ (FinDist.pure 0) (1 / 2) hβ = ![![3 / 8, 3 / 8], ![1 / 4, 0]]

/-! ### The flow polytope and the policy read off a point -/

/-- [Al, Ch. 3] `x ∈ Q_ν(β)` when `x` is a nonnegative vector on the feasible pairs that
satisfies the flow equations. The test occupancy is in the polytope; moving the mass of
state `1` to its infeasible action, or putting all mass on staying, leaves it. -/
structure PolytopeSpec (Q : FMDP → FinDist S → ℝ≥0 → (S → A → ℝ) → Prop) : Prop where
  formula : ∀ D ν β x, OnMenu D x → (Q D ν β x ↔ (∀ s a, 0 ≤ x s a) ∧ Flow D ν β x)
  on_menu : ∀ D ν β x, Q D ν β x → OnMenu D x
  witness : Q testD (FinDist.pure 0) (1 / 2) ![![3 / 8, 3 / 8], ![1 / 4, 0]]
  infeasible : ¬ Q testD (FinDist.pure 0) (1 / 2) ![![3 / 8, 3 / 8], ![0, 1 / 4]]
  no_flow : ¬ Q testD (FinDist.pure 0) (1 / 2) ![![1 / 2, 0], ![1 / 2, 0]]

/-- [Al, Ch. 3] The mass of a state is the sum of its feasible-pair masses. -/
structure MassSpec (M : FMDP → (S → A → ℝ) → S → ℝ) : Prop where
  formula : ∀ D x s, OnMenu D x → M D x s = ∑ a ∈ D.feasible s, x s a
  witness : M testD ![![3 / 8, 3 / 8], ![1 / 4, 0]] 0 = 3 / 4

/-- [Al, Ch. 3] Reward or resource use is linear in the occupancy:
`⟨x, r⟩ = ∑_{(s,a) ∈ K} x(s, a) r(s, a)`. -/
structure PairSpec (Pr : FMDP → (S → A → ℝ) → (S → A → ℝ) → ℝ) : Prop where
  formula : ∀ D x r, OnMenu D x → Pr D x r = ∑ s, ∑ a ∈ D.feasible s, x s a * r s a
  witness : Pr testD ![![3 / 8, 3 / 8], ![1 / 4, 0]] testD.reward = 7 / 8

/-- [Al, Ch. 3] The policy read off `x` normalizes the row of each state of positive
mass, `π(a | s) = x(s, a) / ∑_b x(s, b)`, and is the fallback `f` where the row is zero.
The test occupancy reads off the uniform law at state `0`. -/
structure ReadOffSpec
    (R : ∀ D : FMDP, ∀ x : S → A → ℝ, (∀ s a, 0 ≤ x s a) → Pol D → Pol D) : Prop where
  positive : ∀ D x hx f s, 0 < ∑ a ∈ D.feasible s, x s a → ∀ m : D.feasible s,
    (R D x hx f s).pmf m = x s m / ∑ a ∈ D.feasible s, x s a
  zero : ∀ D x hx f s, ∑ a ∈ D.feasible s, x s a = 0 → R D x hx f s = f s
  witness : ∀ hx, ∀ m : testD.feasible 0,
    (R testD ![![3 / 8, 3 / 8], ![1 / 4, 0]] hx testπ 0).pmf m = 1 / 2

/-! ### The Lagrangian and the dual program

The primal maximizes `⟨x, r⟩` over `x ∈ Q_ν(β)` subject to `⟨x, cᵢ⟩ ≤ bᵢ`. Its dual
minimizes `(1 - β) ∑ₛ ν(s) v(s) + ∑ᵢ pᵢ bᵢ` over `p ≥ 0` and `v` with
`v(s) ≥ r(s, a) - ∑ᵢ pᵢ cᵢ(s, a) + β ∑ⱼ p(j | s, a) v(j)` on `K` [Al, Ch. 3; Pu, §6.9].
-/

/-- [Al, Ch. 3] The Lagrangian problem keeps menus and transitions and has reward
`r - ∑ᵢ pᵢ cᵢ`. -/
structure LagrangianSpec (ι : Type) [Fintype ι]
    (L : FMDP → (ι → S → A → ℝ) → (ι → ℝ) → FMDP) : Prop where
  reward : ∀ D c p s a, (L D c p).reward s a = D.reward s a - ∑ i, p i * c i s a
  transition : ∀ D c p, (L D c p).transitionProb = D.transitionProb
  feasible : ∀ D c p, (L D c p).feasible = D.feasible

/-- [Pu, §6.9; Al, Ch. 3] The dual objective `(1 - β) ∑ₛ ν(s) v(s) + ∑ᵢ pᵢ bᵢ`. -/
structure DualObjSpec (ι : Type) [Fintype ι]
    (B : FMDP → FinDist S → ℝ≥0 → (ι → ℝ) → (ι → ℝ) → (S → ℝ) → ℝ) : Prop where
  formula : ∀ D ν β b p v, B D ν β b p v = (1 - (β : ℝ)) * ∑ s, ν.pmf s * v s + ∑ i, p i * b i

/-- The Lagrangian Bellman slack `v(s) - (r(s, a) - ∑ᵢ pᵢ cᵢ(s, a) + β ∑ⱼ p(j | s, a) v(j))`,
written out from the sources so the specifications below do not use a library term. -/
def srcSlack {ι : Type} [Fintype ι] (D : FMDP) (β : ℝ≥0) (c : ι → S → A → ℝ) (p : ι → ℝ)
    (v : S → ℝ) (s : S) (a : A) : ℝ :=
  v s - (D.reward s a - ∑ i, p i * c i s a + β * ∑ j, D.transitionProb s a j * v j)

/-- [Pu, §6.9; Al, Ch. 3] The dual constraint, as a slack. -/
structure SlackSpec (ι : Type) [Fintype ι]
    (Sl : FMDP → ℝ≥0 → (ι → S → A → ℝ) → (ι → ℝ) → (S → ℝ) → S → A → ℝ) : Prop where
  formula : ∀ D β c p v s a, Sl D β c p v s a = srcSlack D β c p v s a

/-- [Pu, §6.9; Al, Ch. 3] Dual feasibility: nonnegative prices and nonnegative slack at
every feasible pair. With price `1` on the funding cost and `β = 1/2`, the value table
`(8/5, 16/5)` of the Lagrangian problem is dual feasible; the zero table is not, and a
negative price is not. -/
structure DualFeasSpec (ι : Type) [Fintype ι]
    (F : FMDP → ℝ≥0 → (ι → S → A → ℝ) → (ι → ℝ) → (S → ℝ) → Prop) : Prop where
  formula : ∀ D β c p v, F D β c p v ↔
    (∀ i, 0 ≤ p i) ∧ ∀ s, ∀ a ∈ D.feasible s, 0 ≤ srcSlack D β c p v s a

/-- The test instance of `DualFeasSpec` with one cost. -/
structure DualFeasTest (F : FMDP → ℝ≥0 → (Fin 1 → S → A → ℝ) → (Fin 1 → ℝ) → (S → ℝ) → Prop) :
    Prop where
  witness : F testD (1 / 2) testCost (fun _ ↦ 1) ![8 / 5, 16 / 5]
  zero_table : ¬ F testD (1 / 2) testCost (fun _ ↦ 1) ![0, 0]
  negative_price : ¬ F testD (1 / 2) testCost (fun _ ↦ -1) ![8 / 5, 16 / 5]

/-- [Al, Ch. 3] Primal feasibility: a point of the flow polytope that meets every
budget `⟨x, cᵢ⟩ ≤ bᵢ`. -/
structure PrimalFeasSpec (ι : Type) [Fintype ι]
    (F : FMDP → FinDist S → ℝ≥0 → (ι → S → A → ℝ) → (ι → ℝ) → (S → A → ℝ) → Prop) :
    Prop where
  formula : ∀ D ν β c b x, OnMenu D x → (F D ν β c b x ↔
    ((∀ s a, 0 ≤ x s a) ∧ Flow D ν β x) ∧ ∀ i, ∑ s, ∑ a ∈ D.feasible s, x s a * c i s a ≤ b i)

/-- [BT, Thm 4.5] Complementary slackness: positive occupancy only where the dual
constraint binds, and a positive price only where the budget binds. Always funding at
state `0` from state `0` has occupancy `((0, 3/5), (2/5, 0))` and uses `3/5`; with budget
`3/5`, price `1` and the table `(8/5, 16/5)` the pair is complementary; with budget `1`
it is not. -/
structure CompSlackSpec (ι : Type) [Fintype ι]
    (C : FMDP → ℝ≥0 → (ι → S → A → ℝ) → (ι → ℝ) → (ι → ℝ) → (S → ℝ) → (S → A → ℝ) → Prop) :
    Prop where
  formula : ∀ D β c b p v x, OnMenu D x → (C D β c b p v x ↔
    (∀ s, ∀ a ∈ D.feasible s, x s a * srcSlack D β c p v s a = 0) ∧
      ∀ i, p i * (b i - ∑ s, ∑ a ∈ D.feasible s, x s a * c i s a) = 0)

/-- The test instance of `CompSlackSpec` with one cost. -/
structure CompSlackTest
    (C : FMDP → ℝ≥0 → (Fin 1 → S → A → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (S → ℝ) →
      (S → A → ℝ) → Prop) : Prop where
  witness : C testD (1 / 2) testCost (fun _ ↦ 3 / 5) (fun _ ↦ 1) ![8 / 5, 16 / 5]
    ![![0, 3 / 5], ![2 / 5, 0]]
  loose_budget : ¬ C testD (1 / 2) testCost (fun _ ↦ 1) (fun _ ↦ 1) ![8 / 5, 16 / 5]
    ![![0, 3 / 5], ![2 / 5, 0]]

end MathEconLib.DynamicProgramming.Fidelity.Occupancy

end
