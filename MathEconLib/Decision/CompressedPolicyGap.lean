/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
public import AffineDecisionLists.Affine

/-!
# Certified welfare gaps for compressed rule-list policies

A decision maker observes a state `x : Bits n` only through a dictionary of binary affine
features `φⱼ(x) = Aⱼ · x + offsetⱼ` and picks one of two actions. The payoff is one when the
action matches the target parity `p · x` and zero otherwise, so the fully informed policy
`target p` earns one in every state. A compressed policy is an ordered list of conjunctions
of feature literals, each with a constant recommendation; the first matching rule decides.

Bo Cowgill's affine decision-list lower bound (the Lake dependency
`affine-decision-lists`, Apache-2.0, pinned at commit
`8e305682ea27b9af4a6241888948a2c79ad6e393`) shows that a covering list with `L` rules cannot
compute the target parity when `65536 L < ρ²`, where `ρ` is the minimum XOR word length of `p`
in the dictionary. This file consumes that theorem unchanged and turns it into welfare
statements for finite state distributions (`FinDist`).

* **Exactness gap.** Under a distribution whose atoms are all at least `m`, every such policy
  loses at least `m` relative to the fully informed optimum; under the uniform distribution it
  loses at least `2⁻ⁿ`.
* **Coin-flip gap.** Running the same reflection polynomial against the list's *own* output
  instead of the target, the Fourier orthogonality step shows that the list misclassifies at
  least a `1727/4096` share of all states. Under the uniform distribution the welfare gap is
  therefore at least `1727/4096 > 0.42`, against `1/2` for a constant recommendation; under
  a distribution with minimum atom `m` it is at least `m · 1727/4096 · 2ⁿ`.
* **Dropped-premise control.** Full support matters: with 257 coordinate features and the
  all-ones parity, the one-rule constant list is inside the quadratic regime, yet a point
  mass on the origin makes its welfare gap exactly zero.

## Main definitions

* `CompressedPolicy.matchPayoff`, `CompressedPolicy.policyValue`,
  `CompressedPolicy.welfareGap`: binary target-matching payoff and its expectation.
* `CompressedPolicy.misclassified`: the states where a policy departs from the target.
* `CompressedPolicy.ruleListAction`: the action recommended by an affine first-match list.

## Main statements

* `CompressedPolicy.welfareGap_eq_sum`: the gap is the probability of misclassification.
* `CompressedPolicy.minAtom_le_welfareGap`: exactness gap from Bo Cowgill's headline theorem.
* `CompressedPolicy.misclassified_fraction_of_default`: the share of misclassified states for
  any first-match list with a default, from the reflection polynomial and Fourier
  orthogonality.
* `CompressedPolicy.coinFlip_le_welfareGap_uniform`: welfare gap at least `1727/4096` under
  the uniform distribution.
* `CompressedPolicy.fullSupport_premise_needed`: zero-probability misclassified states can
  erase the gap.

## Tags

decision lists, interpretable policies, compressed information, welfare gap, parity
-/

@[expose] public section

open BigOperators

namespace MathEconLib.Decision.CompressedPolicy

open MathEconLib.Probability
open AffineDecisionLists (Bits pairing target Rule evaluate evaluatePartial
  evaluateAffinePartial affineTestHolds absorbOffset absorbOffset_eval DistanceAtLeast
  wordVector xorDistance)

noncomputable section

universe u

variable {ι : Type u} {n : ℕ}

/-! ### Target-matching payoff -/

/-- Payoff of action `a` in state `x`: one when the action matches the target parity. -/
def matchPayoff (p x : Bits n) (a : Bool) : ℝ := if a = target p x then 1 else 0

/-- Expected target-matching payoff of a policy under the state distribution `μ`. -/
def policyValue (μ : FinDist (Bits n)) (p : Bits n) (π : Bits n → Bool) : ℝ :=
  μ.expect fun x ↦ matchPayoff p x (π x)

/-- The states at which a policy departs from the target parity. -/
def misclassified (p : Bits n) (π : Bits n → Bool) : Finset (Bits n) :=
  Finset.univ.filter fun x ↦ π x ≠ target p x

/-- Welfare lost by a policy relative to the fully informed policy `target p`. -/
def welfareGap (μ : FinDist (Bits n)) (p : Bits n) (π : Bits n → Bool) : ℝ :=
  policyValue μ p (target p) - policyValue μ p π

/-- The fully informed policy earns one in every state. -/
theorem informedValue_eq_one (μ : FinDist (Bits n)) (p : Bits n) :
    policyValue μ p (target p) = 1 := by
  simpa [policyValue, matchPayoff] using μ.expect_const (1 : ℝ)

/-- The fully informed policy is optimal among all policies, informed or not. -/
theorem policyValue_le_informed (μ : FinDist (Bits n)) (p : Bits n) (π : Bits n → Bool) :
    policyValue μ p π ≤ policyValue μ p (target p) := by
  rw [informedValue_eq_one]
  calc policyValue μ p π ≤ μ.expect fun _ ↦ (1 : ℝ) :=
        μ.expect_mono _ _ fun x ↦ by
          simp only [matchPayoff]
          split_ifs <;> norm_num
    _ = 1 := μ.expect_const 1

/-- The welfare gap is the probability of the misclassified states. -/
theorem welfareGap_eq_sum (μ : FinDist (Bits n)) (p : Bits n) (π : Bits n → Bool) :
    welfareGap μ p π = ∑ x ∈ misclassified p π, μ.pmf x := by
  have h : welfareGap μ p π = ∑ x, (μ.pmf x - μ.pmf x * matchPayoff p x (π x)) := by
    rw [Finset.sum_sub_distrib, μ.sum_one, welfareGap, informedValue_eq_one, policyValue,
      FinDist.expect_eq_sum]
    simp only [smul_eq_mul]
  rw [h, misclassified, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : π x = target p x <;> simp [matchPayoff, hx]

/-- One misclassified state costs at least its own probability. -/
theorem pmf_le_welfareGap (μ : FinDist (Bits n)) (p : Bits n) (π : Bits n → Bool)
    {x₀ : Bits n} (hx : π x₀ ≠ target p x₀) : μ.pmf x₀ ≤ welfareGap μ p π := by
  rw [welfareGap_eq_sum]
  exact Finset.single_le_sum (fun x _ ↦ μ.nonneg x) (by simp [misclassified, hx])

/-- With every atom at least `m`, the gap is at least `m` per misclassified state. -/
theorem card_mul_le_welfareGap (μ : FinDist (Bits n)) (p : Bits n) (π : Bits n → Bool)
    {m : ℝ} (hm : ∀ x, m ≤ μ.pmf x) :
    ((misclassified p π).card : ℝ) * m ≤ welfareGap μ p π := by
  rw [welfareGap_eq_sum]
  simpa [nsmul_eq_mul] using
    Finset.card_nsmul_le_sum (misclassified p π) (fun x ↦ μ.pmf x) m fun x _ ↦ hm x

/-- The input space has `2ⁿ` states. -/
theorem card_bits (n : ℕ) : Fintype.card (Bits n) = 2 ^ n := by
  simp [Bits, Fintype.card_fun, ZMod.card]

/-- Under the uniform distribution the gap is the misclassified share of states. -/
theorem welfareGap_uniform (p : Bits n) (π : Bits n → Bool) :
    welfareGap FinDist.uniform p π = ((misclassified p π).card : ℝ) / 2 ^ n := by
  rw [welfareGap_eq_sum, div_eq_mul_inv]
  simp [FinDist.uniform_pmf, card_bits]

/-! ### Affine first-match rule lists -/

/-- The action recommended by an affine first-match list, with fallback `d` on uncovered
states. -/
def ruleListAction (A : ι → Bits n) (offset : ι → ZMod 2) (rules : List (Rule ι))
    (d : Bool) (x : Bits n) : Bool :=
  (evaluateAffinePartial A offset rules x).getD d

/-- Every state matches some rule. -/
def Covers (A : ι → Bits n) (offset : ι → ZMod 2) (rules : List (Rule ι)) : Prop :=
  ∀ x, (evaluateAffinePartial A offset rules x).isSome

/-- A correct covering recommendation makes the partial evaluation equal the target. -/
theorem evaluateAffinePartial_eq_of_correct {A : ι → Bits n} {offset : ι → ZMod 2}
    {rules : List (Rule ι)} (hcov : Covers A offset rules) {p : Bits n} {d : Bool}
    (h : ∀ x, ruleListAction A offset rules d x = target p x) (x : Bits n) :
    evaluateAffinePartial A offset rules x = some (target p x) := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hcov x)
  have hx := h x
  rw [ruleListAction, hb, Option.getD_some] at hx
  rw [hb, hx]

/-- Bo Cowgill's affine theorem, read as a statement about recommendations: a covering list
with `65536 L < ρ²` misclassifies some state. Here `ρ` is the exact XOR distance and the
dictionary spans. -/
theorem exists_misclassified_of_covering (A : ι → Bits n) (offset : ι → ZMod 2)
    {p : Bits n} (hp : p ≠ 0) (hspan : Submodule.span (ZMod 2) (Set.range A) = ⊤)
    (rules : List (Rule ι)) (hcov : Covers A offset rules)
    (hshort : 65536 * rules.length < xorDistance A p ^ 2) (d : Bool) :
    ∃ x, ruleListAction A offset rules d x ≠ target p x := by
  by_contra! h
  have hb := AffineDecisionLists.affine_quadratic_lower_bound A offset p hp hspan rules
    (evaluateAffinePartial_eq_of_correct hcov h)
  exact absurd hb (not_le.mpr hshort)

/-- The same conclusion from any lower bound `ρ` on the XOR distance, without a spanning
hypothesis, through Bo Cowgill's covering theorem and offset absorption. -/
theorem exists_misclassified_of_distance (A : ι → Bits n) (offset : ι → ZMod 2)
    {p : Bits n} (hp : p ≠ 0) {ρ : ℕ} (hρ : DistanceAtLeast A p ρ)
    (rules : List (Rule ι)) (hcov : Covers A offset rules)
    (hshort : 65536 * rules.length < ρ ^ 2) (d : Bool) :
    ∃ x, ruleListAction A offset rules d x ≠ target p x := by
  by_contra! h
  have hc : ∀ x, evaluatePartial A (rules.map (absorbOffset offset)) x = some (target p x) :=
    fun x ↦ (absorbOffset_eval A offset rules x).trans
      (evaluateAffinePartial_eq_of_correct hcov h x)
  have hb := AffineDecisionLists.covering_quadratic_lower_bound A p hp ρ hρ _ hc
  rw [List.length_map] at hb
  exact absurd hb (not_le.mpr hshort)

/-- **Exactness gap.** Under a state distribution whose atoms are all at least `m`, a short
covering rule list loses at least `m` relative to the fully informed optimum. -/
theorem minAtom_le_welfareGap (A : ι → Bits n) (offset : ι → ZMod 2)
    {p : Bits n} (hp : p ≠ 0) (hspan : Submodule.span (ZMod 2) (Set.range A) = ⊤)
    (rules : List (Rule ι)) (hcov : Covers A offset rules)
    (hshort : 65536 * rules.length < xorDistance A p ^ 2) (d : Bool)
    (μ : FinDist (Bits n)) {m : ℝ} (hm : ∀ x, m ≤ μ.pmf x) :
    m ≤ welfareGap μ p (ruleListAction A offset rules d) := by
  obtain ⟨x, hx⟩ := exists_misclassified_of_covering A offset hp hspan rules hcov hshort d
  exact (hm x).trans (pmf_le_welfareGap μ p _ hx)

/-- **Uniform client of the exactness gap.** Under uniformly distributed states the gap is at
least `2⁻ⁿ`. -/
theorem inv_two_pow_le_welfareGap_uniform (A : ι → Bits n) (offset : ι → ZMod 2)
    {p : Bits n} (hp : p ≠ 0) (hspan : Submodule.span (ZMod 2) (Set.range A) = ⊤)
    (rules : List (Rule ι)) (hcov : Covers A offset rules)
    (hshort : 65536 * rules.length < xorDistance A p ^ 2) (d : Bool) :
    ((2 : ℝ) ^ n)⁻¹ ≤ welfareGap FinDist.uniform p (ruleListAction A offset rules d) :=
  minAtom_le_welfareGap A offset hp hspan rules hcov hshort d FinDist.uniform fun x ↦ by
    simp [FinDist.uniform_pmf, card_bits]

/-! ### Coin-flip gap from the reflection polynomial -/

/-- The approximation error lies in `[0, 1]` for approximations in `[0, 1]`. -/
theorem error_mem_Icc (b : Bool) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    0 ≤ AffineDecisionLists.error b q ∧ AffineDecisionLists.error b q ≤ 1 := by
  cases b <;>
    simp only [AffineDecisionLists.error, Bool.false_eq_true, ite_false, ite_true] <;>
    constructor <;> linarith

/-- **Misclassified share of a first-match list with a default.** Bo Cowgill's witness
program for the list's own output gives a reflection polynomial `q` of degree at most `2T`
that tracks that output with mean error at most `5s/T + 1/T²`. Fourier orthogonality forces
mean error exactly `1/2` against any parity of XOR distance above `2T`, so at least a
`1/2 - 5s/T - 1/T²` share of states is misclassified. -/
theorem misclassified_fraction_of_default (A : ι → Bits n) {p : Bits n} (hp : p ≠ 0)
    {ρ : ℕ} (hρ : DistanceAtLeast A p ρ) (rules : List (Rule ι)) (d : Bool) {s T : ℕ}
    (hs : 1 ≤ s) (hm : rules.length ≤ s ^ 2) (hT : 0 < T) (hTρ : T + T < ρ) :
    (Fintype.card (Bits n) : ℝ) * (1 / 2 - 5 * s / T - 1 / (T : ℝ) ^ 2) ≤
      ((misclassified p (evaluate A d rules)).card : ℝ) := by
  classical
  obtain ⟨P⟩ := AffineDecisionLists.list_program A d rules (s := (s : ℝ)) (by exact_mod_cast hs)
  let a := Real.sqrt (T : ℝ)
  let q : Bits n → ℝ := fun x ↦ AffineDecisionLists.approx P.S a T (P.b x)
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hT0 : (T : ℝ) ≠ 0 := hT'.ne'
  have ha : 0 < a := Real.sqrt_pos.2 hT'
  have ha2 : a ^ 2 = T := Real.sq_sqrt hT'.le
  have hspos : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hm' : (rules.length : ℝ) ≤ (s : ℝ) ^ 2 := by exact_mod_cast hm
  have hW : ∑ x, P.W x ≤ (Fintype.card (Bits n) : ℝ) * (5 * s) := by
    apply P.total.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hh : (4 * (rules.length : ℝ)) / s ≤ 4 * s := by
      rw [div_le_iff₀ hspos]
      nlinarith
    linarith
  have hpoint : ∀ x, AffineDecisionLists.error (evaluate A d rules x) (q x) ≤
      P.W x / T + 1 / (T : ℝ) ^ 2 := by
    intro x
    cases h : evaluate A d rules x with
    | false =>
      have hh := AffineDecisionLists.approx_negative_error (P.negative x h) ha hT
      rw [ha2] at hh
      simp only [AffineDecisionLists.error, Bool.false_eq_true, ite_false]
      have he : (1 + (T : ℝ) * P.W x) / (T : ℝ) ^ 2 = P.W x / T + 1 / (T : ℝ) ^ 2 := by
        calc (1 + (T : ℝ) * P.W x) / (T : ℝ) ^ 2
            = 1 / (T : ℝ) ^ 2 + (T : ℝ) * P.W x / ((T : ℝ) * T) := by
              rw [add_div, pow_two]
          _ = 1 / (T : ℝ) ^ 2 + P.W x / T := by rw [mul_div_mul_left _ _ hT0]
          _ = P.W x / T + 1 / (T : ℝ) ^ 2 := add_comm _ _
      exact hh.trans_eq he
    | true =>
      have hh := AffineDecisionLists.approx_positive_error (P.positive x h) ha hT
      rw [ha2] at hh
      simp only [AffineDecisionLists.error, ite_true]
      exact hh.trans (le_add_of_nonneg_right (by positivity))
  have hsum : ∑ x, AffineDecisionLists.error (evaluate A d rules x) (q x) ≤
      (Fintype.card (Bits n) : ℝ) * (5 * s / T + 1 / (T : ℝ) ^ 2) := by
    calc ∑ x, AffineDecisionLists.error (evaluate A d rules x) (q x)
        ≤ ∑ x, (P.W x / T + 1 / (T : ℝ) ^ 2) := Finset.sum_le_sum fun x _ ↦ hpoint x
      _ = (∑ x, P.W x) / T + (Fintype.card (Bits n) : ℝ) * (1 / (T : ℝ) ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_div, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
      _ ≤ (Fintype.card (Bits n) : ℝ) * (5 * s) / T +
          (Fintype.card (Bits n) : ℝ) * (1 / (T : ℝ) ^ 2) := by
        gcongr
      _ = (Fintype.card (Bits n) : ℝ) * (5 * s / T + 1 / (T : ℝ) ^ 2) := by ring
  have hdeg := AffineDecisionLists.approx_degree A P.S a P.b P.degree T
  have hz := AffineDecisionLists.correlation_zero_of_degree A hρ (d := T + T) hTρ hdeg
  change AffineDecisionLists.correlation p q = 0 at hz
  have htot := AffineDecisionLists.total_error_eq p hp q
  rw [hz, add_zero] at htot
  have hcmp : ∀ x, AffineDecisionLists.error (target p x) (q x) ≤
      AffineDecisionLists.error (evaluate A d rules x) (q x) +
        (if evaluate A d rules x ≠ target p x then (1 : ℝ) else 0) := by
    intro x
    have h0 : 0 ≤ q x := AffineDecisionLists.approx_nonneg _ _ _ _
    have h1 : q x ≤ 1 := AffineDecisionLists.approx_le_one _ _ hT _
    by_cases hx : evaluate A d rules x = target p x
    · rw [hx]
      simp
    · rw [if_pos hx]
      linarith [(error_mem_Icc (target p x) h0 h1).2,
        (error_mem_Icc (evaluate A d rules x) h0 h1).1]
  have hcount : ∑ x, AffineDecisionLists.error (target p x) (q x) ≤
      ∑ x, AffineDecisionLists.error (evaluate A d rules x) (q x) +
        ((misclassified p (evaluate A d rules)).card : ℝ) := by
    calc ∑ x, AffineDecisionLists.error (target p x) (q x)
        ≤ ∑ x, (AffineDecisionLists.error (evaluate A d rules x) (q x) +
            (if evaluate A d rules x ≠ target p x then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum fun x _ ↦ hcmp x
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_boole, misclassified]
  have hfinal : (Fintype.card (Bits n) : ℝ) / 2 ≤
      (Fintype.card (Bits n) : ℝ) * (5 * s / T + 1 / (T : ℝ) ^ 2) +
        ((misclassified p (evaluate A d rules)).card : ℝ) := by
    rw [← htot]
    linarith
  linarith

/-- The first-match list obtained by turning the last rule of a covering affine list into its
default computes the same recommendation. -/
theorem ruleListAction_eq_evaluate (A : ι → Bits n) (offset : ι → ZMod 2)
    (rules : List (Rule ι)) (hcov : Covers A offset rules) (d : Bool)
    (hne : rules.map (absorbOffset offset) ≠ []) :
    ruleListAction A offset rules d =
      evaluate A ((rules.map (absorbOffset offset)).getLast hne).label
        (rules.map (absorbOffset offset)).dropLast := by
  funext x
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hcov x)
  have h1 : evaluatePartial A ((rules.map (absorbOffset offset)).dropLast ++
      [(rules.map (absorbOffset offset)).getLast hne]) x = some b := by
    rw [List.dropLast_append_getLast hne, absorbOffset_eval, hb]
  rw [AffineDecisionLists.partial_append_last A _ _ x b h1, ruleListAction, hb, Option.getD_some]

/-- **Coin-flip share.** A covering affine list with `65536 L < ρ²` misclassifies at least a
`1727/4096` share of the `2ⁿ` states. -/
theorem coinFlip_le_card_misclassified (A : ι → Bits n) (offset : ι → ZMod 2)
    {p : Bits n} (hp : p ≠ 0) {ρ : ℕ} (hρ : DistanceAtLeast A p ρ)
    (rules : List (Rule ι)) (hcov : Covers A offset rules)
    (hshort : 65536 * rules.length < ρ ^ 2) (d : Bool) :
    (1727 / 4096 : ℝ) * 2 ^ n ≤
      ((misclassified p (ruleListAction A offset rules d)).card : ℝ) := by
  have hne0 : rules ≠ [] := by
    rintro rfl
    have h := hcov 0
    simp [evaluateAffinePartial] at h
  have hne : rules.map (absorbOffset offset) ≠ [] := by simpa using hne0
  rw [ruleListAction_eq_evaluate A offset rules hcov d hne]
  obtain ⟨s, hs_def⟩ : ∃ s, s = Nat.sqrt rules.length + 1 := ⟨_, rfl⟩
  have hL : 0 < rules.length := List.length_pos_iff.mpr hne0
  have hroot : 1 ≤ Nat.sqrt rules.length := Nat.sqrt_pos.mpr hL
  have hs1 : 1 ≤ s := by omega
  have hlt : rules.length < s ^ 2 := by
    rw [hs_def]
    exact Nat.lt_succ_sqrt' rules.length
  have hm : ((rules.map (absorbOffset offset)).dropLast).length ≤ s ^ 2 := by
    rw [List.length_dropLast, List.length_map]
    exact (Nat.sub_le _ _).trans hlt.le
  have hsq : s ^ 2 ≤ 4 * rules.length := by
    have hh : s ≤ 2 * Nat.sqrt rules.length := by omega
    calc s ^ 2 ≤ (2 * Nat.sqrt rules.length) ^ 2 := Nat.pow_le_pow_left hh _
      _ = 4 * (Nat.sqrt rules.length) ^ 2 := by ring
      _ ≤ 4 * rules.length := Nat.mul_le_mul_left _ (Nat.sqrt_le' rules.length)
  have h128 : 128 * s < ρ := by
    by_contra! hle
    have h1 : ρ ^ 2 ≤ (128 * s) ^ 2 := Nat.pow_le_pow_left hle _
    have h2 : (128 * s) ^ 2 ≤ 65536 * rules.length := by
      calc (128 * s) ^ 2 = 16384 * s ^ 2 := by ring
        _ ≤ 16384 * (4 * rules.length) := Nat.mul_le_mul_left _ hsq
        _ = 65536 * rules.length := by ring
    exact absurd (h1.trans h2) (not_le.mpr hshort)
  have hR := misclassified_fraction_of_default A hp hρ
    (rules.map (absorbOffset offset)).dropLast
    ((rules.map (absorbOffset offset)).getLast hne).label (s := s) (T := 64 * s) hs1 hm
    (by omega) (by omega)
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hspos : (0 : ℝ) < s := by linarith
  have e1 : 5 * (s : ℝ) / ((64 * s : ℕ) : ℝ) = 5 / 64 := by
    push_cast
    rw [div_eq_iff (mul_pos (by norm_num) hspos).ne']
    ring
  have e2 : (1 : ℝ) / ((64 * s : ℕ) : ℝ) ^ 2 ≤ 1 / 4096 := by
    apply one_div_le_one_div_of_le (by norm_num)
    push_cast
    nlinarith
  rw [e1, card_bits, Nat.cast_pow, Nat.cast_ofNat] at hR
  have hc : (0 : ℝ) ≤ 2 ^ n := by positivity
  have key := mul_nonneg hc (sub_nonneg.mpr e2)
  linarith

/-- **Coin-flip welfare gap, uniform client.** Under uniformly distributed states, a covering
affine list with `65536 L < ρ²` loses at least `1727/4096 > 0.42` of the informed welfare,
close to the `1/2` lost by a constant recommendation. -/
theorem coinFlip_le_welfareGap_uniform (A : ι → Bits n) (offset : ι → ZMod 2)
    {p : Bits n} (hp : p ≠ 0) {ρ : ℕ} (hρ : DistanceAtLeast A p ρ)
    (rules : List (Rule ι)) (hcov : Covers A offset rules)
    (hshort : 65536 * rules.length < ρ ^ 2) (d : Bool) :
    (1727 / 4096 : ℝ) ≤ welfareGap FinDist.uniform p (ruleListAction A offset rules d) := by
  rw [welfareGap_uniform, le_div_iff₀ (by positivity)]
  exact coinFlip_le_card_misclassified A offset hp hρ rules hcov hshort d

/-- **Coin-flip welfare gap, full-support client.** Under a distribution whose atoms are all
at least `m ≥ 0`, the gap is at least `m · 1727/4096 · 2ⁿ`, which exceeds the exactness gap
`m` by a factor of order `2ⁿ`. -/
theorem coinFlip_minAtom_le_welfareGap (A : ι → Bits n) (offset : ι → ZMod 2)
    {p : Bits n} (hp : p ≠ 0) {ρ : ℕ} (hρ : DistanceAtLeast A p ρ)
    (rules : List (Rule ι)) (hcov : Covers A offset rules)
    (hshort : 65536 * rules.length < ρ ^ 2) (d : Bool)
    (μ : FinDist (Bits n)) {m : ℝ} (hm0 : 0 ≤ m) (hm : ∀ x, m ≤ μ.pmf x) :
    m * ((1727 / 4096 : ℝ) * 2 ^ n) ≤ welfareGap μ p (ruleListAction A offset rules d) := by
  have h := coinFlip_le_card_misclassified A offset hp hρ rules hcov hshort d
  calc m * ((1727 / 4096 : ℝ) * 2 ^ n)
      ≤ m * ((misclassified p (ruleListAction A offset rules d)).card : ℝ) :=
        mul_le_mul_of_nonneg_left h hm0
    _ = ((misclassified p (ruleListAction A offset rules d)).card : ℝ) * m := mul_comm _ _
    _ ≤ _ := card_mul_le_welfareGap μ p _ hm

/-! ### Dropped-premise control -/

/-- The one-rule list that always recommends `false`. -/
def alwaysFalse : List (Rule ι) := [⟨∅, false⟩]

/-- The constant list matches every state and returns `false`. -/
theorem evaluateAffinePartial_alwaysFalse (A : ι → Bits n) (offset : ι → ZMod 2)
    (x : Bits n) : evaluateAffinePartial A offset (alwaysFalse (ι := ι)) x = some false := by
  have h : affineTestHolds A offset (⟨∅, false⟩ : Rule ι) x := fun l hl ↦ by simp at hl
  simp [evaluateAffinePartial, alwaysFalse, h]

/-- The constant list covers every state. -/
theorem covers_alwaysFalse (A : ι → Bits n) (offset : ι → ZMod 2) :
    Covers A offset (alwaysFalse (ι := ι)) := fun x ↦ by
  simp [evaluateAffinePartial_alwaysFalse]

/-- The constant list recommends `false` everywhere. -/
theorem ruleListAction_alwaysFalse (A : ι → Bits n) (offset : ι → ZMod 2) (d : Bool)
    (x : Bits n) : ruleListAction A offset (alwaysFalse (ι := ι)) d x = false := by
  simp [ruleListAction, evaluateAffinePartial_alwaysFalse]

/-- A point mass on the origin sees no welfare loss from the constant list: the origin is
never misclassified, and every misclassified state has probability zero. -/
theorem welfareGap_pure_zero_alwaysFalse (A : ι → Bits n) (offset : ι → ZMod 2)
    (p : Bits n) (d : Bool) :
    welfareGap (FinDist.pure 0) p (ruleListAction A offset (alwaysFalse (ι := ι)) d) = 0 := by
  rw [welfareGap_eq_sum]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [FinDist.pure_pmf, if_neg]
  rintro rfl
  simp [misclassified, ruleListAction_alwaysFalse, target, pairing] at hx

/-- The coordinate dictionary `eᵢ`. -/
def coordinateFeatures (n : ℕ) : Fin n → Bits n := fun i ↦ Pi.single i 1

/-- The all-ones parity. -/
def allOnes (n : ℕ) : Bits n := fun _ ↦ 1

/-- A coordinate missing from a word is zero in its XOR. -/
theorem wordVector_coordinate_of_not_mem (w : List (Fin n)) (i : Fin n) (hi : i ∉ w) :
    wordVector (coordinateFeatures n) w i = 0 := by
  induction w with
  | nil => simp [wordVector]
  | cons j w ih =>
    rw [List.mem_cons, not_or] at hi
    have h := ih hi.2
    simp only [wordVector, List.map_cons, List.sum_cons, Pi.add_apply] at h ⊢
    rw [h, add_zero]
    simp [coordinateFeatures, Pi.single_apply, hi.1]

/-- In the coordinate dictionary the all-ones parity needs every coordinate. -/
theorem coordinate_distance (n : ℕ) :
    DistanceAtLeast (coordinateFeatures n) (allOnes n) n := by
  intro w hw
  have hsub : (Finset.univ : Finset (Fin n)) ⊆ w.toFinset := by
    intro i _
    rw [List.mem_toFinset]
    by_contra hi
    have h := wordVector_coordinate_of_not_mem w i hi
    rw [hw] at h
    exact one_ne_zero h
  calc n = (Finset.univ : Finset (Fin n)).card := by simp
    _ ≤ w.toFinset.card := Finset.card_le_card hsub
    _ ≤ w.length := List.toFinset_card_le w

/-- **Dropped-premise control.** With 257 coordinate features and the all-ones parity, the
one-rule constant list satisfies `65536 L < ρ²`, so Bo Cowgill's theorem makes it misclassify
some state. Yet under a point mass on the origin, which drops full support, its welfare gap is
exactly zero. -/
theorem fullSupport_premise_needed :
    65536 * (alwaysFalse (ι := Fin 257)).length < 257 ^ 2 ∧
      (∃ x, ruleListAction (coordinateFeatures 257) 0 alwaysFalse false x ≠
        target (allOnes 257) x) ∧
      welfareGap (FinDist.pure 0) (allOnes 257)
        (ruleListAction (coordinateFeatures 257) 0 alwaysFalse false) = 0 := by
  have hshort : 65536 * (alwaysFalse (ι := Fin 257)).length < 257 ^ 2 := by
    norm_num [alwaysFalse]
  have hp : allOnes 257 ≠ 0 := fun h ↦ by
    have := congrFun h 0
    simp [allOnes] at this
  exact ⟨hshort,
    exists_misclassified_of_distance _ _ hp (coordinate_distance 257) _
      (covers_alwaysFalse _ _) hshort false,
    welfareGap_pure_zero_alwaysFalse _ _ _ _⟩

end

end MathEconLib.Decision.CompressedPolicy
