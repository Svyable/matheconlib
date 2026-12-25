/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.DynamicProgramming.BellmanInstrumentPolyhedra
public import MathEconLib.ForMathlib.Order.PosetPolytopeFaces

/-!
# Policy chambers for tiered schedules

A tiered schedule assigns a cumulative level `θ p` to each tier `p` of a finite
poset, monotonically and between `0` and `1`: a point of Stanley's order
polytope. Rewards often respond to the marginal amount at each tier rather than
to the cumulative level, that is, to the image of `θ` under Stanley's transfer
map `orderToChain`, a point of the chain polytope (R. P. Stanley, *Two poset
polytopes*, Discrete Comput. Geom. 1 (1986), 9–23, doi:10.1007/BF02187680).

When those marginal amounts are reward instruments with fixed menus and a fixed
transition law, the exact multi-instrument policy polyhedron of
`BellmanInstrumentPolyhedra` describes, in increment coordinates, where a
stationary policy is optimal. This file transports that polyhedron to schedule
coordinates.

## Main results

* `mem_scheduleChamber_iff`, `scheduleChamber_bijOn`: a schedule keeps the
  policy optimal exactly when its increments lie in the increment chamber, and
  the transfer map is a bijection from the schedules in the order polytope
  that keep the policy optimal onto the increments in the chain polytope that
  do. The increment side is convex (`convex_incrementChamber`).
* `convex_scheduleChamber_of_chain`: when every principal ideal is a chain,
  the schedule region is convex, because the transfer map is affine on the
  order polytope (`orderToChain_convexCombination`, the consumer side of the
  cap-face criterion `isExposed_image_orderToChain_iff`).
* `scheduleChamber_eq_iUnion`: in schedule coordinates the region is the union,
  over the finitely many lower-maximum chambers, of the points of that chamber
  that satisfy linear inequalities in the schedule itself.
* `adoption_scheduleChamber_not_convex` (falsifier): a one-state adoption
  decision in which two schedules each keep the decision maker out, while their
  average makes adoption strictly better. So the schedule region is not convex,
  although the increment region always is. Reading the increment polyhedron as
  a polyhedron in schedule coordinates is wrong whenever two tiers have a least
  common upper tier. Such a tier has a principal ideal that is not a chain,
  which is exactly where the cap-face criterion fails.
-/

@[expose] public section

namespace MathEconLib.DynamicProgramming.FiniteMarkovDecisionProblem

open NNReal MathEconLib.Order

section Schedules

variable {S A P : Type*} [Fintype S] [PartialOrder P] [Fintype P]
  (D : FiniteMarkovDecisionProblem S A)

/-- The increment chamber: the exact multi-instrument policy polyhedron, with
one instrument for each tier. -/
def incrementChamber (g : P → S → A → ℝ) (π : S → A) (β : ℝ≥0) (hβ : β < 1) :
    Set (P → ℝ) :=
  {y | ∀ s a, a ∈ D.feasible s →
    0 ≤ D.policyGap π β hβ s a + ∑ i, y i * (D.replaceReward (g i)).policyGap π β hβ s a}

/-- The schedule chamber: the schedules at which `π` is optimal when rewards
respond to the increments of the schedule. -/
def scheduleChamber (g : P → S → A → ℝ) (π : S → A) (β : ℝ≥0) (hβ : β < 1) :
    Set (P → ℝ) :=
  {θ | (D.multiReward g (orderToChain θ)).policyValue π β hβ =
    (D.multiReward g (orderToChain θ)).optimalValue β hβ}

omit [PartialOrder P] in
theorem mem_incrementChamber_iff (g : P → S → A → ℝ) {π : S → A}
    (hπ : D.IsFeasiblePolicy π) (β : ℝ≥0) (hβ : β < 1) (y : P → ℝ) :
    y ∈ D.incrementChamber g π β hβ ↔
      (D.multiReward g y).policyValue π β hβ = (D.multiReward g y).optimalValue β hβ :=
  (D.multiReward_policy_optimal_iff g y hπ β hβ).symm

theorem mem_scheduleChamber_iff (g : P → S → A → ℝ) {π : S → A}
    (hπ : D.IsFeasiblePolicy π) (β : ℝ≥0) (hβ : β < 1) (θ : P → ℝ) :
    θ ∈ D.scheduleChamber g π β hβ ↔ orderToChain θ ∈ D.incrementChamber g π β hβ :=
  (D.mem_incrementChamber_iff g hπ β hβ (orderToChain θ)).symm

omit [PartialOrder P] in
/-- The increment chamber is an intersection of closed halfspaces, so it is
convex. -/
theorem convex_incrementChamber (g : P → S → A → ℝ) (π : S → A) (β : ℝ≥0)
    (hβ : β < 1) : Convex ℝ (D.incrementChamber g π β hβ) := by
  intro y hy z hz a b ha hb hab
  simp only [incrementChamber, Set.mem_ofPred_eq] at hy hz ⊢
  intro s c hc
  have he : (∑ i, (a • y + b • z) i * (D.replaceReward (g i)).policyGap π β hβ s c) =
      a * (∑ i, y i * (D.replaceReward (g i)).policyGap π β hβ s c) +
        b * (∑ i, z i * (D.replaceReward (g i)).policyGap π β hβ s c) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [he]
  have hgap : D.policyGap π β hβ s c =
      a * D.policyGap π β hβ s c + b * D.policyGap π β hβ s c := by
    rw [← add_mul, hab, one_mul]
  have k1 := mul_nonneg ha (hy s c hc)
  have k2 := mul_nonneg hb (hz s c hc)
  rw [mul_add] at k1 k2
  linarith

/-- Exact transport of the policy chamber: the transfer map is a bijection
from the schedules in the order polytope at which `π` is optimal onto the
increments in the chain polytope at which `π` is optimal. -/
theorem scheduleChamber_bijOn (g : P → S → A → ℝ) {π : S → A}
    (hπ : D.IsFeasiblePolicy π) (β : ℝ≥0) (hβ : β < 1) :
    Set.BijOn orderToChain (orderPolytope P ∩ D.scheduleChamber g π β hβ)
      (chainPolytope P ∩ D.incrementChamber g π β hβ) := by
  refine ⟨fun θ hθ => ⟨orderToChain_mem_chainPolytope hθ.1,
      (D.mem_scheduleChamber_iff g hπ β hβ θ).1 hθ.2⟩,
    orderToChain_injective.injOn, fun y hy => ?_⟩
  refine ⟨chainToOrder y, ⟨chainToOrder_mem_orderPolytope hy.1, ?_⟩,
    orderToChain_chainToOrder hy.1⟩
  rw [D.mem_scheduleChamber_iff g hπ β hβ, orderToChain_chainToOrder hy.1]
  exact hy.2

theorem image_scheduleChamber (g : P → S → A → ℝ) {π : S → A}
    (hπ : D.IsFeasiblePolicy π) (β : ℝ≥0) (hβ : β < 1) :
    orderToChain '' (orderPolytope P ∩ D.scheduleChamber g π β hβ) =
      chainPolytope P ∩ D.incrementChamber g π β hβ :=
  (D.scheduleChamber_bijOn g hπ β hβ).image_eq

/-- When every principal ideal is a chain, the schedules in the order polytope
at which `π` is optimal form a convex set. -/
theorem convex_scheduleChamber_of_chain (hchain : ∀ p : P, IsChain (· ≤ ·) (Set.Iic p))
    (g : P → S → A → ℝ) {π : S → A} (hπ : D.IsFeasiblePolicy π) (β : ℝ≥0)
    (hβ : β < 1) : Convex ℝ (orderPolytope P ∩ D.scheduleChamber g π β hβ) := by
  intro x hx z hz a b ha hb hab
  refine ⟨convex_orderPolytope hx.1 hz.1 ha hb hab, ?_⟩
  rw [D.mem_scheduleChamber_iff g hπ β hβ,
    orderToChain_convexCombination hchain hx.1 hz.1 ha hb hab]
  exact D.convex_incrementChamber g π β hβ ((D.mem_scheduleChamber_iff g hπ β hβ x).1 hx.2)
    ((D.mem_scheduleChamber_iff g hπ β hβ z).1 hz.2) ha hb hab

/-- On a lower-maximum chamber where the chamber map is exact, membership in
the schedule chamber is a system of linear inequalities in the schedule. -/
theorem mem_scheduleChamber_iff_chamber (g : P → S → A → ℝ) {π : S → A}
    (hπ : D.IsFeasiblePolicy π) (β : ℝ≥0) (hβ : β < 1) {σ : P → Option P}
    {θ : P → ℝ} (hσθ : chamberTransfer σ θ = orderToChain θ) :
    θ ∈ D.scheduleChamber g π β hβ ↔
      chamberLinearMap σ θ ∈ D.incrementChamber g π β hβ := by
  rw [D.mem_scheduleChamber_iff g hπ β hβ, chamberLinearMap_apply, hσθ]

/-- In schedule coordinates, the region where `π` is optimal is a finite union:
for each chamber, the points of that chamber whose image under the linear
chamber map lies in the increment chamber. -/
theorem scheduleChamber_eq_iUnion (g : P → S → A → ℝ) {π : S → A}
    (hπ : D.IsFeasiblePolicy π) (β : ℝ≥0) (hβ : β < 1) :
    D.scheduleChamber g π β hβ = ⋃ σ : {σ : P → Option P // IsChamber σ},
      {θ | chamberTransfer σ.1 θ = orderToChain θ} ∩
        chamberLinearMap σ.1 ⁻¹' D.incrementChamber g π β hβ := by
  ext θ
  simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
  constructor
  · intro h
    obtain ⟨σ, hσ, hσθ⟩ := exists_exact_chamber θ
    exact ⟨⟨σ, hσ⟩, hσθ, (D.mem_scheduleChamber_iff_chamber g hπ β hβ hσθ).1 h⟩
  · rintro ⟨σ, hσθ, h⟩
    exact (D.mem_scheduleChamber_iff_chamber g hπ β hβ hσθ).2 h

end Schedules

/-! ### Zero-reward policies -/

section ZeroReward

variable {S A : Type*} [Fintype S] (D : FiniteMarkovDecisionProblem S A)

/-- A policy that earns nothing along its own actions has value zero. -/
theorem policyValue_eq_zero_of_reward {π : S → A} (β : ℝ≥0) (hβ : β < 1)
    (h : ∀ s, D.reward s (π s) = 0) : D.policyValue π β hβ = 0 := by
  symm
  apply D.eq_policyValue π β hβ
  funext s
  simp [policyOperator, objective, expectedContinuation, h]

/-- For such a policy, the one-step gap of an action is minus its reward. -/
theorem policyGap_eq_neg_reward {π : S → A} (β : ℝ≥0) (hβ : β < 1)
    (h : ∀ s, D.reward s (π s) = 0) (s : S) (a : A) :
    D.policyGap π β hβ s a = -D.reward s a := by
  unfold policyGap
  rw [D.policyValue_eq_zero_of_reward β hβ h]
  simp [objective, expectedContinuation]

end ZeroReward

/-! ### Falsifier: averaging schedules can trigger adoption -/

section Adoption

variable {P : Type*} [PartialOrder P] [Fintype P]

/-- A single decision maker chooses whether to adopt (`true`) or stay out
(`false`). Nothing is paid at base and the state never changes. -/
def adoptionProblem : FiniteMarkovDecisionProblem Unit Bool where
  feasible := fun _ => Finset.univ
  feasible_nonempty := fun _ => ⟨false, Finset.mem_univ _⟩
  reward := fun _ _ => 0
  transitionProb := fun _ _ _ => 1
  transitionProb_nonneg := fun _ _ _ => zero_le_one
  transitionProb_sum := fun _ _ => by simp

/-- The instrument for tier `i`: adopting pays one unit of the increment at
tier `c`, and nothing else is paid. -/
def adoptionDirection [DecidableEq P] (c : P) (i : P) (_ : Unit) (a : Bool) : ℝ :=
  if a = true then (if i = c then 1 else 0) else 0

/-- The policy that never adopts. -/
def stayOut (_ : Unit) : Bool := false

theorem stayOut_feasible : adoptionProblem.IsFeasiblePolicy stayOut :=
  fun _ => Finset.mem_univ _

omit [PartialOrder P] in
theorem sum_mul_adoptionDirection [DecidableEq P] (c : P) (y : P → ℝ) (s : Unit)
    (a : Bool) : ∑ i, y i * adoptionDirection c i s a = if a = true then y c else 0 := by
  cases a
  · simp [adoptionDirection]
  · simp [adoptionDirection]

omit [PartialOrder P] in
/-- With increments `y`, staying out is optimal exactly when the increment at
tier `c` is not positive. -/
theorem adoption_optimal_iff [DecidableEq P] (c : P) (y : P → ℝ) (β : ℝ≥0) (hβ : β < 1) :
    (adoptionProblem.multiReward (adoptionDirection c) y).policyValue stayOut β hβ =
        (adoptionProblem.multiReward (adoptionDirection c) y).optimalValue β hβ ↔
      y c ≤ 0 := by
  rw [adoptionProblem.multiReward_policy_optimal_iff (adoptionDirection c) y
    stayOut_feasible β hβ]
  have h0 : ∀ s a, adoptionProblem.policyGap stayOut β hβ s a = 0 := fun s a =>
    (adoptionProblem.policyGap_eq_neg_reward (π := stayOut) β hβ (fun _ => rfl) s a).trans
      (by simp [adoptionProblem])
  have hi : ∀ i s a,
      (adoptionProblem.replaceReward (adoptionDirection c i)).policyGap stayOut β hβ s a =
        -adoptionDirection c i s a := fun i s a =>
    (adoptionProblem.replaceReward (adoptionDirection c i)).policyGap_eq_neg_reward
      (π := stayOut) β hβ
      (fun _ => by simp [replaceReward, adoptionDirection, stayOut]) s a
  simp only [h0, hi, mul_neg, Finset.sum_neg_distrib, zero_add]
  constructor
  · intro h
    have hh := h () true (Finset.mem_univ _)
    rw [sum_mul_adoptionDirection] at hh
    simpa using hh
  · intro h s a _
    rw [sum_mul_adoptionDirection]
    cases a
    · simp
    · simpa using h

/-- With rewards that respond to the increments of a schedule, staying out is
optimal exactly when the schedule's increment at tier `c` is not positive. -/
theorem adoption_mem_scheduleChamber_iff [DecidableEq P] (c : P) (β : ℝ≥0) (hβ : β < 1)
    (θ : P → ℝ) :
    θ ∈ adoptionProblem.scheduleChamber (adoptionDirection c) stayOut β hβ ↔
      orderToChain θ c ≤ 0 :=
  adoption_optimal_iff c (orderToChain θ) β hβ

/-- Falsifier. Let `c` be a least common upper tier of incomparable tiers `a`
and `b`. The schedules that switch on at `a` and at `b` each keep the decision
maker out, but their average makes adoption strictly better. So the schedule
region where staying out is optimal is not convex, although the increment
region is. -/
theorem adoption_scheduleChamber_not_convex [DecidableEq P] {a b c : P} (hba : ¬ b ≤ a)
    (hac : a < c) (hbc : b < c) (hjoin : ∀ q, a ≤ q → b ≤ q → c ≤ q) (β : ℝ≥0)
    (hβ : β < 1) :
    upIndicator a ∈ orderPolytope P ∩
        adoptionProblem.scheduleChamber (adoptionDirection c) stayOut β hβ ∧
      upIndicator b ∈ orderPolytope P ∩
        adoptionProblem.scheduleChamber (adoptionDirection c) stayOut β hβ ∧
      (1 / 2 : ℝ) • upIndicator a + (1 / 2 : ℝ) • upIndicator b ∉
        adoptionProblem.scheduleChamber (adoptionDirection c) stayOut β hβ ∧
      ¬ Convex ℝ (orderPolytope P ∩
        adoptionProblem.scheduleChamber (adoptionDirection c) stayOut β hβ) ∧
      Convex ℝ (chainPolytope P ∩
        adoptionProblem.incrementChamber (adoptionDirection c) stayOut β hβ) := by
  have hA : upIndicator a ∈ orderPolytope P ∩
      adoptionProblem.scheduleChamber (adoptionDirection c) stayOut β hβ :=
    ⟨upIndicator_mem_orderPolytope a,
      (adoption_mem_scheduleChamber_iff c β hβ _).2 (orderToChain_upIndicator_eq_zero hac).le⟩
  have hB : upIndicator b ∈ orderPolytope P ∩
      adoptionProblem.scheduleChamber (adoptionDirection c) stayOut β hβ :=
    ⟨upIndicator_mem_orderPolytope b,
      (adoption_mem_scheduleChamber_iff c β hβ _).2 (orderToChain_upIndicator_eq_zero hbc).le⟩
  have hM : (1 / 2 : ℝ) • upIndicator a + (1 / 2 : ℝ) • upIndicator b ∉
      adoptionProblem.scheduleChamber (adoptionDirection c) stayOut β hβ := by
    rw [adoption_mem_scheduleChamber_iff, orderToChain_midpoint hba hac hbc hjoin]
    norm_num
  refine ⟨hA, hB, hM, fun hconv => ?_,
    convex_chainPolytope.inter (adoptionProblem.convex_incrementChamber _ _ _ _)⟩
  have hh : (0 : ℝ) ≤ 1 / 2 := by norm_num
  exact hM (hconv hA hB hh hh (by norm_num)).2

end Adoption

end MathEconLib.DynamicProgramming.FiniteMarkovDecisionProblem
