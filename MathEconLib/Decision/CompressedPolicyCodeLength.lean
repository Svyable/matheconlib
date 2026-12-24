/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Decision.CompressedPolicyGap
public import MathEconLib.Decision.DescriptionLength

/-!
# Description budgets and the compressed-policy welfare gap

`MathEconLib.Decision.CompressedPolicyGap` measures compression of a rule-list policy by its
number of rules `L`: a covering list with `65536 L < ρ²` loses at least `1727/4096` of welfare
under the uniform state distribution. Here compression is measured in bits instead. The policy is
written as a message of rules drawn from a finite rule vocabulary `R` and sent through a uniquely
decodable binary codebook `c`, and the budget is the literal length of that message.

Two facts about literal messages (`MathEconLib.Decision.DescriptionLength`) carry the budget to
the rule count: every codeword has at least one bit, and by Kraft–McMillan and Shannon's
source-coding bound the message costs at least `L · H(type)` bits, where `type` is the empirical
frequency of rules in the list. Hence `L · max 1 H(type)` bits are needed, and

* **budget gap**: any covering policy described in fewer than `ρ² / 65536` bits loses at least
  `1727/4096` under the uniform distribution;
* **entropy-scaled gap**: the threshold rises to `ρ² · max 1 H(type) / 65536` bits for a list
  whose rules are diverse;
* both transfer to every state distribution whose atoms are at least `m`.

The bound uses literal, integer code lengths. Ideal real lengths satisfy only the entropy part,
and the integer floor `L ≤ length` fails for them
(`DescriptionLength.ideal_length_below_symbol_count`).

## Main statements

* `CompressedPolicy.coinFlip_le_welfareGap_of_messageLength`: the budget gap.
* `CompressedPolicy.coinFlip_le_welfareGap_of_entropy_budget`: the entropy-scaled gap.
* `CompressedPolicy.coinFlip_minAtom_le_welfareGap_of_entropy_budget`: full-support version.
* `CompressedPolicy.decodability_needed`: with a zero-bit, non-decodable codebook an exact
  policy fits every budget, so unique decodability is load-bearing.

## Tags

decision lists, description length, Kraft inequality, source coding, welfare gap
-/

@[expose] public section

namespace MathEconLib.Decision.CompressedPolicy

open MathEconLib.Probability MathEconLib.Decision.DescriptionLength
open AffineDecisionLists (Bits Rule DistanceAtLeast pairing target evaluateAffinePartial
  affineTestHolds)

noncomputable section

universe u v

variable {ι : Type u} {n : ℕ} {R : Type v}

/-- A short description in bits forces a short rule list. -/
theorem short_of_messageLength (rule : R → Rule ι) (c : R → List Bool)
    (hdec : InformationTheory.IsUniquelyDecodable (Set.range c)) {ρ : ℕ} (xs : List R)
    (hbudget : 65536 * messageLength c xs < ρ ^ 2) :
    65536 * (xs.map rule).length < ρ ^ 2 := by
  rw [List.length_map]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (length_le_messageLength c hdec xs)) hbudget

/-- **Budget gap.** A covering rule list written in fewer than `ρ² / 65536` literal bits through
a uniquely decodable codebook loses at least `1727/4096` of welfare under the uniform
distribution. -/
theorem coinFlip_le_welfareGap_of_messageLength (A : ι → Bits n) (offset : ι → ZMod 2)
    {p : Bits n} (hp : p ≠ 0) {ρ : ℕ} (hρ : DistanceAtLeast A p ρ)
    (rule : R → Rule ι) (c : R → List Bool)
    (hdec : InformationTheory.IsUniquelyDecodable (Set.range c)) (xs : List R)
    (hcov : Covers A offset (xs.map rule)) (hbudget : 65536 * messageLength c xs < ρ ^ 2)
    (d : Bool) :
    (1727 / 4096 : ℝ) ≤ welfareGap FinDist.uniform p (ruleListAction A offset (xs.map rule) d) :=
  coinFlip_le_welfareGap_uniform A offset hp hρ _ hcov
    (short_of_messageLength rule c hdec xs hbudget) d

/-- An entropy-scaled budget also forces a short rule list. -/
theorem short_of_entropy_budget [Fintype R] [DecidableEq R] (rule : R → Rule ι)
    (c : R → List Bool)
    (hc : Function.Injective c) (hdec : InformationTheory.IsUniquelyDecodable (Set.range c))
    {ρ : ℕ} (xs : List R)
    (hbudget : 65536 * (messageLength c xs : ℝ) < ρ ^ 2 * max 1 (entropyBits (typeOf xs))) :
    65536 * (xs.map rule).length < ρ ^ 2 := by
  rw [List.length_map]
  set H := max 1 (entropyBits (typeOf xs))
  have hH : 0 < H := lt_of_lt_of_le one_pos (le_max_left _ _)
  have h1 := length_mul_max_le_messageLength c hc hdec xs
  have h2 : (65536 * xs.length : ℝ) * H < (ρ ^ 2 : ℝ) * H := by
    calc (65536 * xs.length : ℝ) * H = 65536 * (xs.length * H) := by ring
      _ ≤ 65536 * (messageLength c xs : ℝ) := by gcongr
      _ < (ρ ^ 2 : ℝ) * H := hbudget
  have h3 : (65536 * xs.length : ℝ) < ρ ^ 2 := lt_of_mul_lt_mul_right h2 hH.le
  exact_mod_cast h3

/-- **Entropy-scaled budget gap.** A covering rule list whose literal description costs fewer
than `ρ² · max 1 H(type) / 65536` bits, with `type` the empirical frequency of its rules, loses at
least `1727/4096` of welfare under the uniform distribution. -/
theorem coinFlip_le_welfareGap_of_entropy_budget [Fintype R] [DecidableEq R]
    (A : ι → Bits n) (offset : ι → ZMod 2) {p : Bits n} (hp : p ≠ 0) {ρ : ℕ}
    (hρ : DistanceAtLeast A p ρ)
    (rule : R → Rule ι) (c : R → List Bool) (hc : Function.Injective c)
    (hdec : InformationTheory.IsUniquelyDecodable (Set.range c)) (xs : List R)
    (hcov : Covers A offset (xs.map rule))
    (hbudget : 65536 * (messageLength c xs : ℝ) < ρ ^ 2 * max 1 (entropyBits (typeOf xs)))
    (d : Bool) :
    (1727 / 4096 : ℝ) ≤ welfareGap FinDist.uniform p (ruleListAction A offset (xs.map rule) d) :=
  coinFlip_le_welfareGap_uniform A offset hp hρ _ hcov
    (short_of_entropy_budget rule c hc hdec xs hbudget) d

/-- **Entropy-scaled budget gap, full-support client.** Under a state distribution whose atoms are
all at least `m ≥ 0`, the same budget forces a welfare gap of at least `m · (1727/4096) · 2ⁿ`. -/
theorem coinFlip_minAtom_le_welfareGap_of_entropy_budget [Fintype R] [DecidableEq R]
    (A : ι → Bits n) (offset : ι → ZMod 2) {p : Bits n} (hp : p ≠ 0) {ρ : ℕ}
    (hρ : DistanceAtLeast A p ρ)
    (rule : R → Rule ι) (c : R → List Bool) (hc : Function.Injective c)
    (hdec : InformationTheory.IsUniquelyDecodable (Set.range c)) (xs : List R)
    (hcov : Covers A offset (xs.map rule))
    (hbudget : 65536 * (messageLength c xs : ℝ) < ρ ^ 2 * max 1 (entropyBits (typeOf xs)))
    (d : Bool) (μ : FinDist (Bits n)) {m : ℝ} (hm0 : 0 ≤ m) (hm : ∀ x, m ≤ μ.pmf x) :
    m * ((1727 / 4096 : ℝ) * 2 ^ n) ≤ welfareGap μ p (ruleListAction A offset (xs.map rule) d) :=
  coinFlip_minAtom_le_welfareGap A offset hp hρ _ hcov
    (short_of_entropy_budget rule c hc hdec xs hbudget) d μ hm0 hm

/-! ### Decodability is load-bearing -/

/-- The single feature of the one-bit falsifier: the bit itself. -/
def oneBitFeature : Unit → Bits 1 := fun _ _ ↦ 1

/-- The target parity of the one-bit falsifier: the bit itself. -/
def oneBitTarget : Bits 1 := fun _ ↦ 1

/-- "If the bit is one, act." -/
def oneBitAct : Rule Unit := ⟨{((), 1)}, true⟩

/-- The catch-all rule "otherwise, do not act". -/
def oneBitDefault : Rule Unit := ⟨∅, false⟩

/-- Rule vocabulary of the falsifier. -/
def oneBitRule (b : Bool) : Rule Unit := if b then oneBitAct else oneBitDefault

open Classical in
theorem evaluate_oneBitRule (x : Bits 1) :
    evaluateAffinePartial oneBitFeature 0 ([true, false].map oneBitRule) x =
      some (target oneBitTarget x) := by
  have hmap : [true, false].map oneBitRule = [oneBitAct, oneBitDefault] := rfl
  rw [hmap]
  change (if affineTestHolds oneBitFeature 0 oneBitAct x then some true
      else if affineTestHolds oneBitFeature 0 oneBitDefault x then some false else none) =
    some (target oneBitTarget x)
  have h2 : affineTestHolds oneBitFeature 0 oneBitDefault x := fun l hl ↦
    absurd hl (Finset.notMem_empty l)
  have key : affineTestHolds oneBitFeature 0 oneBitAct x ↔ x 0 = 1 := by
    simp [affineTestHolds, AffineDecisionLists.affineValue, pairing, oneBitAct, oneBitFeature]
  have ht : target oneBitTarget x = decide (x 0 ≠ 0) := by
    simp [target, pairing, oneBitTarget]
  rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (x 0) with h | h
  · have hn : ¬ affineTestHolds oneBitFeature 0 oneBitAct x := by
      rw [key, h]
      decide
    rw [ite_eq_right hn, ite_eq_left h2, ht, h]
    rfl
  · rw [ite_eq_left (key.mpr h), ht, h]
    rfl

/-- **Decodability is needed.** A codebook that spends zero bits on every rule (and so is not
uniquely decodable) describes the exact two-rule policy "act if the bit is one, otherwise do not"
within every budget, here `65536 · 0 < 1²` with `ρ = 1`, yet that policy has welfare gap `0`.
Without unique decodability the description budget says nothing about the rule count. -/
theorem decodability_needed :
    oneBitTarget ≠ 0 ∧ DistanceAtLeast oneBitFeature oneBitTarget 1 ∧
      Covers oneBitFeature 0 ([true, false].map oneBitRule) ∧
      65536 * messageLength (fun _ : Bool ↦ ([] : List Bool)) [true, false] < 1 ^ 2 ∧
      welfareGap FinDist.uniform oneBitTarget
        (ruleListAction oneBitFeature 0 ([true, false].map oneBitRule) false) = 0 := by
  have hp : oneBitTarget ≠ 0 := fun h ↦ by
    have := congrFun h 0
    simp [oneBitTarget] at this
  refine ⟨hp, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rcases w with _ | ⟨a, w⟩
    · rw [AffineDecisionLists.wordVector_nil] at hw
      exact absurd hw.symm hp
    · simp
  · intro x
    rw [evaluate_oneBitRule]
    rfl
  · simp [messageLength]
  · rw [welfareGap_eq_sum]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    simp only [misclassified, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact (hx (by rw [ruleListAction, evaluate_oneBitRule]; rfl)).elim

end

end MathEconLib.Decision.CompressedPolicy
