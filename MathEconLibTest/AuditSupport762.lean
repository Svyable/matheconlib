import MathEconLib.Auction.Affiliation.CondExpGeneral

/-! Held independent companion to Ruiz Chen's #762 (c75ea16e).
    No changes to the author branch. Proof candidate; verification not run. -/

namespace MathEconLib.Auction.Affiliation
open MeasureTheory
open scoped Function

/-- The positive support of a nonnegative affiliated weight is a sublattice. -/
theorem audit762_support_meet_join {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : Affiliated f) (hf0 : 0 ≤ f) {x y : Fin n → ℝ}
    (hx : 0 < f x) (hy : 0 < f y) :
    0 < f (x ⊓ y) ∧ 0 < f (x ⊔ y) := by
  have hp : 0 < f (x ⊔ y) * f (x ⊓ y) :=
    lt_of_lt_of_le (mul_pos hx hy) (hf x y)
  constructor
  · by_contra! h
    exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (hf0 _) h) hp
  · by_contra! h
    exact not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h (hf0 _)) hp

/-- Nonnegativity of the payoff-density product requires nonnegativity only where the
density is strictly positive. -/
theorem audit762_product_nonneg {n : ℕ} {f g : (Fin n → ℝ) → ℝ}
    (hf0 : 0 ≤ f) (hg0 : ∀ x, 0 < f x → 0 ≤ g x) :
    0 ≤ fun x => g x * f x := by
  intro x
  change 0 ≤ g x * f x
  by_cases hx : 0 < f x
  · exact mul_nonneg (hg0 x hx) (hf0 x)
  · have hz : f x = 0 := le_antisymm (le_of_not_gt hx) (hf0 x)
    rw [hz, mul_zero]

/-- Support-local four-functions inequality, with the pinned products in #762. -/
theorem audit762_fourFunctionsLE_slice_mul {n : ℕ} {f g : (Fin n → ℝ) → ℝ}
    (hf : Affiliated f) (hf0 : 0 ≤ f) (hg : MonotoneOn g {x | 0 < f x})
    (hg0 : ∀ x, 0 < f x → 0 ≤ g x) (i : Fin n) {t t' : ℝ} (ht : t ≤ t') :
    FourFunctionsLE (fun z => g (z[i ↦ t]) * f (z[i ↦ t])) (fun z => f (z[i ↦ t']))
      (fun z => f (z[i ↦ t]))
      (fun z => g (z[i ↦ t']) * f (z[i ↦ t'])) := by
  intro z w
  dsimp only
  have ha : f (z[i ↦ t]) * f (w[i ↦ t']) ≤ f ((z ⊓ w)[i ↦ t]) * f ((z ⊔ w)[i ↦ t']) := by
    have hs := hf (z[i ↦ t]) (w[i ↦ t'])
    rw [Function.update_sup_update, Function.update_inf_update, sup_of_le_right ht,
      inf_of_le_left ht] at hs
    linarith
  by_cases hp : 0 < f (z[i ↦ t]) * f (w[i ↦ t'])
  · have hx : 0 < f (z[i ↦ t]) := by
      by_contra! h
      exact not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h (hf0 _)) hp
    have hy : 0 < f (w[i ↦ t']) := by
      by_contra! h
      exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (hf0 _) h) hp
    have hpair := audit762_support_meet_join hf hf0 hx hy
    rw [Function.update_sup_update, Function.update_inf_update, sup_of_le_right ht,
      inf_of_le_left ht] at hpair
    have hj : 0 < f ((z ⊔ w)[i ↦ t']) := hpair.2
    have hb : g (z[i ↦ t]) ≤ g ((z ⊔ w)[i ↦ t']) := by
      refine hg hx hj fun k => ?_
      obtain rfl | hk := eq_or_ne k i
      · simpa using ht
      · simp only [Function.update_of_ne hk, Pi.sup_apply]
        exact le_sup_left
    calc g (z[i ↦ t]) * f (z[i ↦ t]) * f (w[i ↦ t']) =
        g (z[i ↦ t]) * (f (z[i ↦ t]) * f (w[i ↦ t'])) := by ring
      _ ≤ g ((z ⊔ w)[i ↦ t']) * (f ((z ⊓ w)[i ↦ t]) * f ((z ⊔ w)[i ↦ t'])) :=
          mul_le_mul hb ha (mul_nonneg (hf0 _) (hf0 _)) (hg0 _ hj)
      _ = f ((z ⊓ w)[i ↦ t]) * (g ((z ⊔ w)[i ↦ t']) * f ((z ⊔ w)[i ↦ t'])) := by ring
  · have hz : f (z[i ↦ t]) * f (w[i ↦ t']) = 0 :=
      le_antisymm (le_of_not_gt hp) (mul_nonneg (hf0 _) (hf0 _))
    calc g (z[i ↦ t]) * f (z[i ↦ t]) * f (w[i ↦ t']) =
        g (z[i ↦ t]) * (f (z[i ↦ t]) * f (w[i ↦ t'])) := by ring
      _ = 0 := by rw [hz,mul_zero]
      _ ≤ f ((z ⊓ w)[i ↦ t]) * (g ((z ⊔ w)[i ↦ t']) * f ((z ⊔ w)[i ↦ t'])) :=
          mul_nonneg (hf0 _) (audit762_product_nonneg hf0 hg0 _)

theorem audit762_marginalList_mul_le {n : ℕ} {μ : Measure ℝ} [SigmaFinite μ]
    {f g : (Fin n → ℝ) → ℝ} (hf : Affiliated f) (hf0 : 0 ≤ f) (hg : MonotoneOn g {x | 0 < f x})
    (hg0 : ∀ x, 0 < f x → 0 ≤ g x) (i : Fin n) (l : List (Fin n)) {t t' : ℝ} (ht : t ≤ t')
    (h₁ : FibreIntegrable μ (fun z => g (z[i ↦ t]) * f (z[i ↦ t])) l)
    (h₂ : FibreIntegrable μ (fun z => f (z[i ↦ t'])) l)
    (h₃ : FibreIntegrable μ (fun z => f (z[i ↦ t])) l)
    (h₄ : FibreIntegrable μ (fun z => g (z[i ↦ t']) * f (z[i ↦ t'])) l)
    (x : Fin n → ℝ) :
    marginalList μ (fun z => g (z[i ↦ t]) * f (z[i ↦ t])) l x
        * marginalList μ (fun z => f (z[i ↦ t'])) l x ≤ marginalList μ (fun z => f (z[i ↦ t])) l x
        * marginalList μ (fun z => g (z[i ↦ t']) * f (z[i ↦ t'])) l x := by
  have key := fourFunctionsLE_marginalList l (audit762_fourFunctionsLE_slice_mul hf hf0 hg hg0 i ht)
    (fun z => audit762_product_nonneg hf0 hg0 (z[i ↦ t]))
    (fun z => hf0 (z[i ↦ t']))
    (fun z => hf0 (z[i ↦ t]))
    (fun z => audit762_product_nonneg hf0 hg0 (z[i ↦ t']))
    h₁ h₂ h₃ h₄ x x
  simpa only [inf_idem, sup_idem] using key

theorem audit762_condNumer_mul_condDenom_le {n : ℕ} {μ : Measure ℝ} [SigmaFinite μ]
    {f g : (Fin n → ℝ) → ℝ} (hf : Affiliated f) (hf0 : 0 ≤ f) (hg : MonotoneOn g {x | 0 < f x})
    (hg0 : ∀ x, 0 < f x → 0 ≤ g x) (i : Fin n) {t t' : ℝ} (ht : t ≤ t')
    (h₁ : FibreIntegrable μ (fun z => g (z[i ↦ t]) * f (z[i ↦ t])) (rivals i))
    (h₂ : FibreIntegrable μ (fun z => f (z[i ↦ t'])) (rivals i))
    (h₃ : FibreIntegrable μ (fun z => f (z[i ↦ t])) (rivals i))
    (h₄ : FibreIntegrable μ (fun z => g (z[i ↦ t']) * f (z[i ↦ t'])) (rivals i)) :
    condNumer μ f g i t * condDenom μ f i t' ≤ condDenom μ f i t * condNumer μ f g i t' :=
  audit762_marginalList_mul_le hf hf0 hg hg0 i (rivals i) ht h₁ h₂ h₃ h₄ 0

theorem audit762_monotoneOn_condExp {n : ℕ} {μ : Measure ℝ} [SigmaFinite μ]
    {f g : (Fin n → ℝ) → ℝ} (hf : Affiliated f) (hf0 : 0 ≤ f) (hg : MonotoneOn g {x | 0 < f x})
    (hg0 : ∀ x, 0 < f x → 0 ≤ g x) (i : Fin n)
    (hnum : ∀ t : ℝ, FibreIntegrable μ (fun z => g (z[i ↦ t]) * f (z[i ↦ t])) (rivals i))
    (hden : ∀ t : ℝ, FibreIntegrable μ (fun z => f (z[i ↦ t])) (rivals i)) :
    MonotoneOn (fun t => condNumer μ f g i t / condDenom μ f i t)
      {t : ℝ | 0 < condDenom μ f i t} := by
  intro t ht t' ht' hle
  have ht : 0 < condDenom μ f i t := ht
  have ht' : 0 < condDenom μ f i t' := ht'
  rw [div_le_div_iff₀ ht ht']
  have h := audit762_condNumer_mul_condDenom_le hf hf0 hg hg0 i hle
    (hnum t) (hden t') (hden t) (hnum t')
  linarith

#print axioms audit762_support_meet_join
#print axioms audit762_product_nonneg
#print axioms audit762_fourFunctionsLE_slice_mul
#print axioms audit762_marginalList_mul_le
#print axioms audit762_condNumer_mul_condDenom_le
#print axioms audit762_monotoneOn_condExp
end MathEconLib.Auction.Affiliation
