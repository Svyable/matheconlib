/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLibExamples.AssetPricing.NonconvexFamily
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sharp signed slope-variation budgets for payoff compression

For a payoff agreeing with an affine function plus finitely many signed
hinges, positive and negative hinge mass give separate one-sided loss
budgets. Taking their maximum, rather than their sum, bounds absolute
error. The coefficients may be signed, and only agreement on the finite
union of original prices and conditional means matters.
-/
@[expose] public noncomputable section

open Finset MathEconLib.Probability
namespace MathEconLib.Examples.CompressedCall.ConvexPayoff.SignedVariation

variable {S B I : Type*} [Fintype S] [Fintype B] [DecidableEq B]
  (x : S → ℝ) (r : S → B) (p : FinDist S)

/-- Total positive and negative hinge mass; these are positive and
negative slope variation for a representation with distinct kinks. -/
def positiveMass (P : Finset I) (w : I → ℝ) : ℝ := ∑ j ∈ P, max 0 (w j)

def negativeMass (P : Finset I) (w : I → ℝ) : ℝ := ∑ j ∈ P, max 0 (-w j)

private theorem term_bound {E g w : ℝ} (hg : 0 ≤ g) (hE : g ≤ E) :
    (-E) * max 0 (-w) ≤ w * g ∧ w * g ≤ E * max 0 w := by
  rcases le_total 0 w with hw | hw
  · rw [max_eq_left (neg_nonpos.mpr hw),mul_zero,max_eq_right hw]
    exact ⟨mul_nonneg hw hg,by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hE hw⟩
  · rw [max_eq_right (neg_nonneg.mpr hw),max_eq_left hw,mul_zero]
    exact ⟨by
      have q := mul_le_mul_of_nonpos_left hE hw
      nlinarith only [q],mul_nonpos_of_nonpos_of_nonneg hw hg⟩

/-- Separate upper and lower signed-hinge budgets. In particular, positive
and negative variation never need be added to bound the absolute loss. -/
theorem bound_on (P : Finset I) (w k : I → ℝ) (a c : ℝ) (E : ℝ)
    (h : ∀ K, call x p K - compressed x r p K ≤ E) (f : ℝ → ℝ)
    (hX : ∀ i, f (x i) = c + a * x i + ∑ j ∈ P, w j * max 0 (x i - k j))
    (hY : ∀ b,
      let z := (p.conditionalOnOrSelf {i | r i = b}).expect x
      f z = c + a * z + ∑ j ∈ P, w j * max 0 (z - k j)) :
    (-E) * negativeMass P w ≤ payoffGap x r p f ∧
      payoffGap x r p f ≤ E * positiveMass P w := by
  rw [signed_hinge_gap_on x r p P w k a c f hX hY]
  constructor
  · unfold negativeMass
    rw [mul_sum]
    exact sum_le_sum fun j _ => (term_bound (w := w j) (call_nonnegative x r p (k j)) (h (k j))).1
  · unfold positiveMass
    rw [mul_sum]
    exact sum_le_sum fun j _ => (term_bound (w := w j) (call_nonnegative x r p (k j)) (h (k j))).2

theorem absolute_bound_on (P : Finset I) (w k : I → ℝ) (a c : ℝ) (E : ℝ)
    (h : ∀ K, call x p K - compressed x r p K ≤ E) (f : ℝ → ℝ)
    (hX : ∀ i, f (x i) = c + a * x i + ∑ j ∈ P, w j * max 0 (x i - k j))
    (hY : ∀ b,
      let z := (p.conditionalOnOrSelf {i | r i = b}).expect x
      f z = c + a * z + ∑ j ∈ P, w j * max 0 (z - k j)) :
    |payoffGap x r p f| ≤ E * max (positiveMass P w) (negativeMass P w) := by
  have hE : 0 ≤ E := (call_nonnegative x r p 0).trans (h 0)
  obtain ⟨hl,hu⟩ := bound_on x r p P w k a c E h f hX hY
  refine abs_le.mpr ⟨?_,?_⟩
  · exact (show -(E * max (positiveMass P w) (negativeMass P w)) ≤
      (-E) * negativeMass P w by
      have q := mul_le_mul_of_nonneg_left
        (le_max_right (positiveMass P w) (negativeMass P w)) hE
      linarith only [q]).trans hl
  · exact hu.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hE)

/-- The direct global signed-hinge formulation is the special case where the
finite support agreement holds everywhere. -/
theorem absolute_bound (P : Finset I) (w k : I → ℝ) (a c : ℝ) (E : ℝ)
    (h : ∀ K, call x p K - compressed x r p K ≤ E) :
    |payoffGap x r p (fun z => c + a * z + ∑ j ∈ P, w j * max 0 (z - k j))| ≤
      E * max (positiveMass P w) (negativeMass P w) :=
  absolute_bound_on x r p P w k a c E h _ (fun _ => rfl) (fun _ => rfl)

/-- A strike above all actual and conditional-mean prices has exactly
zero call loss. -/
theorem exists_zero_call : ∃ T, call x p T - compressed x r p T = 0 := by
  classical
  let y : B → ℝ := fun b => (p.conditionalOnOrSelf {i | r i = b}).expect x
  let P : Finset ℝ := insert 0 (univ.image x ∪ univ.image y)
  have hp : P.Nonempty := ⟨0,mem_insert_self _ _⟩
  let T := P.max' hp
  have hx (i : S) : x i ≤ T := P.le_max' _ (mem_insert_of_mem
    (mem_union.mpr (Or.inl (mem_image_of_mem _ (mem_univ i)))))
  have hy (b : B) : y b ≤ T := P.le_max' _ (mem_insert_of_mem
    (mem_union.mpr (Or.inr (mem_image_of_mem _ (mem_univ b)))))
  refine ⟨T,?_⟩
  rw [← gap_call]
  have q := signed_hinge_gap_on x r p (∅ : Finset ℝ) (fun _ => 0) (fun _ => 0) 0 0
    (fun z => max 0 (z-T))
    (fun i => by simp [max_eq_left (sub_nonpos.mpr (hx i))])
    (fun b => by
      change max 0 (y b - T) = 0 + 0 * y b + _
      simp [max_eq_left (sub_nonpos.mpr (hy b))])
  simpa using q

/-- A two-hinge payoff with weights +A and -D has exactly those positive
and negative budgets, independently of the placement of its strikes. -/
theorem two_hinge_budgets (A D : ℝ) (hA : 0 ≤ A) (hD : 0 ≤ D) :
    positiveMass (univ : Finset Bool) (fun b => if b then A else -D) = A ∧
      negativeMass (univ : Finset Bool) (fun b => if b then A else -D) = D := by
  simp [positiveMass,negativeMass,Fintype.univ_bool,max_eq_right hA,max_eq_right hD,
    max_eq_left (neg_nonpos.mpr hA),max_eq_left (neg_nonpos.mpr hD)]

/-- Given an attained worst strike K, place the other sign of hinge at a
zero-loss strike T. Both one-sided bounds then attain their exact endpoints
even when the two variation budgets are prescribed simultaneously. -/
theorem sharp_endpoints (K E A D : ℝ) (hk : call x p K - compressed x r p K = E) :
    ∃ T, call x p T - compressed x r p T = 0 ∧
      payoffGap x r p (fun z => A * max 0 (z-K) + (-D) * max 0 (z-T)) = E * A ∧
      payoffGap x r p (fun z => A * max 0 (z-T) + (-D) * max 0 (z-K)) = (-E) * D := by
  obtain ⟨T,hT⟩ := exists_zero_call x r p
  refine ⟨T,hT,?_,?_⟩
  · have q := signed_hinge_gap x r p (univ : Finset Bool)
      (fun b => if b then A else -D) (fun b => if b then K else T) 0 0
    simpa [Fintype.univ_bool,hk,hT,add_comm,mul_comm] using q
  · have q := signed_hinge_gap x r p (univ : Finset Bool)
      (fun b => if b then A else -D) (fun b => if b then T else K) 0 0
    simpa [Fintype.univ_bool,hk,hT,add_comm,mul_comm] using q

/-! ## The unbounded nonconvex family saturates the positive variation bound. -/
namespace Family

open NonconvexFamily
variable {m : ℕ}

/-- Positive jumps of size two at the m centers, and negative jumps of
size two at the m-1 interior midpoints. The unused last midpoint has
weight zero. -/
def weight (i : Fin m × Bool) : ℝ :=
  if i.2 then 2 else if i.1.val + 1 < m then -2 else 0

def strike (i : Fin m × Bool) : ℝ :=
  if i.2 then center i.1 else center i.1 + 2

private theorem card_prefix (n : ℕ) (hn : n ≤ m) :
    ((univ : Finset (Fin m)).filter fun j => j.val < n).card = n := by
  let e : Fin n ↪ Fin m := Fin.castLEEmb hn
  have he : ((univ : Finset (Fin m)).filter fun j => j.val < n) =
      (univ : Finset (Fin n)).map e := by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_map]
    constructor
    · intro hj
      exact ⟨⟨j.val,hj⟩,Fin.ext rfl⟩
    · rintro ⟨k,rfl⟩
      exact k.isLt
  rw [he,card_map,card_univ,Fintype.card_fin]

theorem positive_variation : positiveMass (univ : Finset (Fin m × Bool)) weight = 2 * (m : ℝ) := by
  unfold positiveMass
  rw [Fintype.sum_prod_type]
  have h (j : Fin m) : (∑ b : Bool, max 0 (weight (j,b))) = 2 := by
    simp [Fintype.univ_bool,weight]
    split_ifs <;> norm_num
  rw [sum_congr rfl fun j _ => h j]
  simp [nsmul_eq_mul,mul_comm]

theorem negative_variation :
    negativeMass (univ : Finset (Fin m × Bool)) weight = 2 * ((m - 1 : ℕ) : ℝ) := by
  unfold negativeMass
  rw [Fintype.sum_prod_type]
  have h (j : Fin m) : (∑ b : Bool, max 0 (-weight (j,b))) = if j.val + 1 < m then 2 else 0 := by
    simp [Fintype.univ_bool,weight]
    split_ifs <;> norm_num
  rw [sum_congr rfl fun j _ => h j,← sum_filter]
  have e : ((univ : Finset (Fin m)).filter fun j => j.val + 1 < m) =
      univ.filter fun j => j.val < m - 1 := by
    ext j
    simp only [mem_filter,mem_univ,true_and]
    omega
  rw [e]
  simp [card_prefix (m := m) (m - 1) (Nat.sub_le _ _),nsmul_eq_mul,mul_comm]

/-- The explicit finite hinge payoff associated with the family. -/
def representation (z : ℝ) : ℝ :=
  1 + (-1) * z + ∑ i : Fin m × Bool, weight i * max 0 (z - strike i)

private def pairDiff (z : ℝ) (j : Fin m) : ℝ :=
  max 0 (z-center j) - max 0 (z-(center j+2))

private theorem pair_value (j k : Fin m) (δ : ℝ) (h0 : 0 ≤ δ) (h2 : δ ≤ 2) :
    pairDiff (4*(k.val : ℝ)+δ) j =
      if j.val < k.val then 2 else if j = k then max 0 (δ-1) else 0 := by
  by_cases h : j.val < k.val
  · have h' : (j.val : ℝ)+1 ≤ (k.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
    rw [ite_eq_left h]
    unfold pairDiff center
    rw [max_eq_right (by linarith only [h',h0] : 0 ≤ 4*(k.val : ℝ)+δ-(4*(j.val : ℝ)+1)),
      max_eq_right (by linarith only [h',h0] : 0 ≤ 4*(k.val : ℝ)+δ-(4*(j.val : ℝ)+1+2))]
    ring
  · rw [ite_eq_right h]
    by_cases e : j = k
    · subst j
      rw [ite_eq_left rfl]
      unfold pairDiff center
      rw [show 4*(k.val : ℝ)+δ-(4*(k.val : ℝ)+1) = δ-1 by ring,
        max_eq_left (by linarith only [h2] : 4*(k.val : ℝ)+δ-(4*(k.val : ℝ)+1+2) ≤ 0),
        sub_zero]
    · rw [ite_eq_right e]
      have he : k.val < j.val := by
        have nh : j.val ≠ k.val := fun q => e (Fin.ext q)
        omega
      have h' : (k.val : ℝ)+1 ≤ (j.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt he
      unfold pairDiff center
      rw [max_eq_left (by linarith only [h',h2] : 4*(k.val : ℝ)+δ-(4*(j.val : ℝ)+1) ≤ 0),
        max_eq_left (by linarith only [h',h2] : 4*(k.val : ℝ)+δ-(4*(j.val : ℝ)+1+2) ≤ 0),
        sub_self]

private theorem sum_pair_value (k : Fin m) (δ : ℝ) (h0 : 0 ≤ δ) (h2 : δ ≤ 2) :
    (∑ j : Fin m, pairDiff (4*(k.val : ℝ)+δ) j) =
      2*(k.val : ℝ)+max 0 (δ-1) := by
  have h (j : Fin m) :
      pairDiff (4*(k.val : ℝ)+δ) j =
      (if j.val < k.val then 2 else 0) + (if j = k then max 0 (δ-1) else 0) := by
    rw [pair_value j k δ h0 h2]
    by_cases e : j = k
    · subst j
      simp
    · simp [e]
  rw [sum_congr rfl fun j _ => h j,sum_add_distrib]
  have hcount : (∑ j : Fin m, if j.val < k.val then (2 : ℝ) else 0) = 2*(k.val : ℝ) := by
    rw [← sum_filter, sum_const, card_prefix (m := m) k.val k.isLt.le]
    simp [nsmul_eq_mul,mul_comm]
  rw [hcount]
  simp

private theorem representation_value (k : Fin m) (δ : ℝ) (h0 : 0 ≤ δ) (h2 : δ ≤ 2) :
    representation (m := m) (4*(k.val : ℝ)+δ) = |δ-1| := by
  let z := 4*(k.val : ℝ)+δ
  have h (j : Fin m) : (∑ b : Bool, weight (j,b) * max 0 (z-strike (j,b))) =
      2 * pairDiff z j := by
    by_cases e : j.val + 1 < m
    · simp [Fintype.univ_bool,weight,strike,e,pairDiff]
      ring
    · have q0 : k.val ≤ j.val := by omega
      have q : (k.val : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast q0
      have hz : max 0 (z-(center j+2)) = 0 := by
        apply max_eq_left
        dsimp [z,center]
        linarith only [q,h2]
      simp [Fintype.univ_bool,weight,strike,e,pairDiff,hz]
  unfold representation
  change 1 + (-1)*z + ∑ i : Fin m × Bool, weight i * max 0 (z-strike i) = _
  rw [Fintype.sum_prod_type,sum_congr rfl fun j _ => h j,← mul_sum]
  change 1 + (-1)*(4*(k.val : ℝ)+δ) + 2*(∑ j : Fin m, pairDiff (4*(k.val : ℝ)+δ) j) = _
  rw [sum_pair_value k δ h0 h2]
  rcases le_total 1 δ with e | e
  · rw [max_eq_right (sub_nonneg.mpr e),abs_of_nonneg (sub_nonneg.mpr e)]
    ring
  · rw [max_eq_left (sub_nonpos.mpr e),abs_of_nonpos (sub_nonpos.mpr e)]
    ring

/-- The signed piecewise-linear representation is exact on all original
prices of the family. -/
theorem representation_price (i : Fin m × Bool) : representation (m := m) (price i) = 1 := by
  rcases i with ⟨j,b⟩
  cases b
  · have h := representation_value j 0 (by norm_num) (by norm_num)
    norm_num [price] at h ⊢
    exact h
  · have h := representation_value j 2 (by norm_num) (by norm_num)
    norm_num [price] at h ⊢
    exact h

/-- The same representation vanishes on every reported conditional mean. -/
theorem representation_center (j : Fin m) : representation (m := m) (center j) = 0 := by
  have h := representation_value j 1 (by norm_num) (by norm_num)
  norm_num [center] at h ⊢
  exact h

/-- Each negative interior midpoint has zero call loss: no report cell
strictly straddles that strike. -/
theorem midpoint_zero (hm : 0 < m) (j : Fin m) :
    call price (law hm) (center j+2) - compressed price report (law hm) (center j+2) = 0 := by
  apply sub_eq_zero.mpr
  symm
  apply (exact_iff_no_straddle price report (law hm) (center j+2)).mpr
  intro i k _ _ he hi
  change i.1 = k.1 at he
  have bounds (l : Fin m × Bool) : 4*(l.1.val : ℝ) ≤ price l ∧ price l ≤ 4*(l.1.val : ℝ)+2 := by
    rcases l with ⟨a,b⟩
    cases b <;> norm_num [price]
  by_cases h : i.1.val ≤ j.val
  · have q : (i.1.val : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast h
    have hk := (bounds k).2
    rw [← he] at hk
    unfold center
    linarith only [q,hk]
  · have h' : (j.val : ℝ)+1 ≤ (i.1.val : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge h)
    unfold center at hi
    linarith only [h', (bounds i).1,hi]

/-- The parent's nearest-center distance payoff is represented exactly on
the finite valuation support by the signed slope jumps of this family. -/
theorem representation_agrees (hm : 0 < m) :
    (∀ i : Fin m × Bool, payoff hm (price i) = representation (m := m) (price i)) ∧
      ∀ j : Fin m, payoff hm (center j) = representation (m := m) (center j) := by
  exact ⟨fun i => (payoff_price hm i).trans (representation_price i).symm,
    fun j => (payoff_center hm j).trans (representation_center j).symm⟩

/-- The exact representation certifies the same loss through signed call
prices. All negative jumps are at zero-loss strikes. -/
theorem signed_family_gap (hm : 0 < m) :
    payoffGap price report (law hm) (payoff hm) =
      ∑ i : Fin m × Bool, weight i * (call price (law hm) (strike i) -
        compressed price report (law hm) (strike i)) := by
  apply signed_hinge_gap_on price report (law hm) univ weight strike (-1) 1 (payoff hm)
  · exact (representation_agrees hm).1
  · intro j
    dsimp only
    rw [conditional_mean hm j]
    exact (representation_agrees hm).2 j

/-- The positive variation bound is attained on the entire unbounded
family, not only asymptotically. -/
theorem saturation (hm : 0 < m) :
    payoffGap price report (law hm) (payoff hm) =
      (1 / (2 * (m : ℝ))) * positiveMass (univ : Finset (Fin m × Bool)) weight := by
  rw [positive_variation,mul_comm]
  exact ratio hm

end Family
end MathEconLib.Examples.CompressedCall.ConvexPayoff.SignedVariation
