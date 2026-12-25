/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.ShannonEntropy
public import MathEconLib.Probability.FinDist.ConditionalExpect

/-!
# Conditional copies on finite laws

Keep an original record, sample a fresh value from its conditional law given
a key, and retain the key. The enlarged law preserves the original marginal
and the joint law of key and new value; old and fresh values have a product
joint mass within each key fiber. Null keys use the existing totalized fallback
but have zero weight in the joint law. The entropy increment is exactly the
conditional entropy of the value given the key.

Inspired by the copy constructions of Tomasz Hoogendijk, Palomar
PALOMAR-2026-12-25-000186, copy5 and copy8 (Apache-2.0), pinned at
https://github.com/TomaszHoogendijk/palomar-proofs/tree/898b76d8698a9e448d2ada4ca0aa257382d52847/freiman-pigarev-reverse-palomar.
This is the classical conditional-copy construction in the library's existing
FinDist vocabulary, not a formal proof of the donor's copy inequalities.
-/

@[expose] public section

open BigOperators

namespace MathEconLib.Probability
namespace FinDist

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
variable [DecidableEq β] [DecidableEq γ]

/-- Conditional law of a value given a key. A null key retains the existing
`conditionalOnOrSelf` fallback, then maps to the value. -/
noncomputable def conditionalValue (d : FinDist α) (key : α → γ) (value : α → β)
    (k : γ) : FinDist β :=
  (d.conditionalOnOrSelf {x | key x = k}).map value

/-- The original law extended by one conditional copy, retaining the full
record rather than just its key. -/
noncomputable def copyGiven (d : FinDist α) (key : α → γ) (value : α → β) :
    FinDist (α × β) :=
  compProd d (fun x ↦ d.conditionalValue key value (key x))

theorem probEvent_key_eq_map (d : FinDist α) (key : α → γ) (k : γ) :
    d.probEvent {x | key x = k} = d.map key k := by
  rw [probEvent_eq_sum_filter, map_apply]
  rfl

/-- Key mass times its conditional value law is the actual key-value joint
mass, including zero-mass keys. -/
theorem map_key_mul_conditionalValue (d : FinDist α) (key : α → γ) (value : α → β)
    (k : γ) (z : β) :
    d.map key k * d.conditionalValue key value k z =
      d.map (fun x ↦ (key x, value x)) (k, z) := by
  rw [← probEvent_key_eq_map, conditionalValue, map_apply, map_apply, Finset.mul_sum]
  simp only [Finset.sum_filter, Prod.mk.injEq]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : key x = k <;> by_cases hz : value x = z
  · simp only [hx, hz, and_self, ↓reduceIte]
    rw [probEvent_mul_conditionalOnOrSelf_apply]
    simp [hx]
  · simp [hx, hz]
  · simp only [hz, ↓reduceIte, hx, false_and]
    rw [probEvent_mul_conditionalOnOrSelf_apply]
    simp [hx]
  · simp [hx, hz]

/-- The original key-value law disintegrates into key marginal and the
conditional value kernel. This is equality of FinDist laws, not a support-
restricted comparison. -/
theorem map_key_value_eq_compProd (d : FinDist α) (key : α → γ) (value : α → β) :
    d.map (fun x ↦ (key x, value x)) =
      compProd (d.map key) (d.conditionalValue key value) := by
  ext x
  obtain ⟨k,z⟩ := x
  exact (d.map_key_mul_conditionalValue key value k z).symm

/-- Marginal transport for any two-stage finite law. The map observes only
the first-stage record, so the second-stage row normalizes away. -/
omit [DecidableEq β] in
theorem compProd_map_base (d : FinDist α) (κ : α → FinDist β) (key : α → γ) :
    (compProd d κ).map (fun x ↦ key x.1) = d.map key := by
  ext k
  rw [map_apply, map_apply, Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
  change (∑ x : α, ∑ y : β, if key x = k then d x * κ x y else 0) =
    ∑ x : α, if key x = k then d x else 0
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : key x = k
  · simp only [hx, ↓reduceIte, ← Finset.mul_sum]
    change d x * (∑ y, (κ x).pmf y) = d x
    rw [(κ x).sum_one, mul_one]
  · simp [hx]

/-- If the second-stage kernel depends only on a key in the first-stage
record, pushing forward to the key and second-stage value commutes with
the two-stage construction. -/
theorem compProd_map_key (d : FinDist α) (key : α → γ) (κ : γ → FinDist β) :
    (compProd d (fun x ↦ κ (key x))).map (fun x ↦ (key x.1, x.2)) =
      compProd (d.map key) κ := by
  ext p
  obtain ⟨k,z⟩ := p
  rw [map_apply, Finset.sum_filter, Fintype.sum_prod_type]
  change (∑ x : α, ∑ y : β,
    if (key x, y) = (k, z) then d x * κ (key x) y else 0) = d.map key k * κ k z
  simp only [Prod.mk.injEq]
  calc
    _ = ∑ x : α, if key x = k then d x * κ k z else 0 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : key x = k
      · simp [hx]
      · simp [hx]
    _ = _ := by
      rw [map_apply, Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : key x = k <;> simp [hx]

/-- Keeping the original record leaves its key marginal unchanged. -/
theorem copyGiven_map_key (d : FinDist α) (key : α → γ) (value : α → β) :
    (d.copyGiven key value).map (fun x ↦ key x.1) = d.map key :=
  d.compProd_map_base _ key

/-- The original record itself has exactly its original law. -/
omit [Fintype γ] in
theorem copyGiven_map_fst [DecidableEq α] (d : FinDist α) (key : α → γ)
    (value : α → β) : (d.copyGiven key value).map Prod.fst = d := by
  have h := d.compProd_map_base (fun x ↦ d.conditionalValue key value (key x)) id
  change (d.copyGiven key value).map Prod.fst = d.map id at h
  rw [h]
  ext x
  rw [map_apply, Finset.sum_filter]
  simp

/-- The copied value paired with the key has exactly the same law as
the original value paired with the key. -/
theorem copyGiven_map_key_new (d : FinDist α) (key : α → γ) (value : α → β) :
    (d.copyGiven key value).map (fun x ↦ (key x.1, x.2)) =
      d.map (fun x ↦ (key x, value x)) := by
  rw [copyGiven, compProd_map_key, ← map_key_value_eq_compProd]

/-- **Conditional-copy factorization, in the actual joint law.** Key, original
value, fresh copy have probability equal to key mass times the two conditional
value masses. A zero key imposes no arbitrary conditional-law requirement.
This is conditional independence given the key, not marginal independence. -/
theorem copyGiven_joint_factorization (d : FinDist α) (key : α → γ)
    (value : α → β) (k : γ) (z w : β) :
    ((d.copyGiven key value).map (fun x ↦ ((key x.1, value x.1), x.2))) ((k,z),w) =
      d.map key k * d.conditionalValue key value k z * d.conditionalValue key value k w := by
  have h := d.compProd_map_key (fun x ↦ (key x, value x))
    (fun x ↦ d.conditionalValue key value x.1)
  change (d.copyGiven key value).map _ =
    compProd (d.map (fun x ↦ (key x, value x))) _ at h
  rw [h]
  change d.map (fun x ↦ (key x, value x)) (k,z) * _ = _
  rw [← d.map_key_mul_conditionalValue key value k z]
  rfl

/-- **Exact entropy price of a conditional copy.** The increase in entropy
is the conditional entropy of value given key, expressed using the already
available Shannon map and chain rule. -/
theorem shannon_copyGiven (d : FinDist α) (key : α → γ) (value : α → β) :
    shannon (d.copyGiven key value) =
      shannon d + shannon (d.map (fun x ↦ (key x, value x))) - shannon (d.map key) := by
  rw [copyGiven, shannon_compProd, map_key_value_eq_compProd, shannon_compProd, expect_map]
  simp only [Function.comp_def]
  ring

end FinDist
end MathEconLib.Probability
