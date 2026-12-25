/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Preorder.Chain
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Order and chain polytopes: exact objective transport

For a finite poset `P`, Stanley's order polytope `O(P)` collects the monotone
maps `P → [0, 1]`, and his chain polytope `C(P)` collects the nonnegative maps
whose sum along every chain is at most one. Stanley's transfer map
`x ↦ (p ↦ x p - max {x q | q < p})` is a bijection `O(P) → C(P)`
(R. P. Stanley, *Two poset polytopes*, Discrete Comput. Geom. 1 (1986),
9–23, doi:10.1007/BF02187680, Theorem 3.2; there the maximum runs over the
elements covered by `p`, which is the same number on `O(P)`).

In economic language, `O(P)` is the set of cumulative adoption profiles that
respect a precedence order and `C(P)` the set of increments that respect a unit
budget on every precedence chain. This file proves the transfer theorem and
derives the exact transport of an arbitrary objective between the two
polytopes, together with the shape of the transported welfare.

## Main results

* `orderToChain_bijOn`: Stanley's transfer map is a bijection `O(P) → C(P)`,
  with explicit inverse `chainToOrder` (maximal chain sums below a point).
* `image_comp_orderToChain`, `isMaxOn_comp_orderToChain_iff`: exact objective
  transport. For any objective `F`, the values of `F ∘ orderToChain` on `O(P)`
  are exactly the values of `F` on `C(P)`, and maximizers correspond.
* `concaveOn_weightedTransfer`: with nonnegative weights, transported welfare
  is concave on all of `P → ℝ`.
* `weightedTransfer_le_chamber`, `exists_exact_chamber`: transported welfare is
  the lower envelope of finitely many linear chamber maps, one for each choice
  of the element that attains the lower maximum.
* `chamber_overstates_welfare` (falsifier): a chamber map that is exact on its
  own chamber, used as a global linear welfare map, reports welfare `2` at a
  point of `O(P)` where every point of `C(P)` has welfare at most `1`.
* `not_exists_affine_eq_orderToChain` (falsifier): whenever two incomparable
  elements have a least common upper bound, no affine map agrees with the
  transfer map on `O(P)`.

The falsifiers apply to the five-point poset `a, b < c < g, h` of Hibi and Li
(T. Hibi and N. Li, *Unimodular equivalence of order and chain polytopes*,
Math. Scand. 118 (2016), 5–12, doi:10.7146/math.scand.a-23291), which controls
when `O(P)` and `C(P)` are unimodularly equivalent; see the test file. The
nonlinearity of the transfer map is a different and weaker phenomenon: it
already occurs for the three-point poset `a, b < c`, which does not contain
that five-point poset.
-/

@[expose] public section

namespace MathEconLib.Order

open Finset

variable {P : Type*} [PartialOrder P] [Fintype P]

/-! ### The two polytopes and the transfer map -/

variable (P) in
/-- Stanley's order polytope: monotone maps into `[0, 1]`. -/
def orderPolytope : Set (P → ℝ) :=
  {x | (∀ p, 0 ≤ x p ∧ x p ≤ 1) ∧ Monotone x}

variable (P) in
/-- Stanley's chain polytope: nonnegative maps with sum at most one on every chain. -/
def chainPolytope : Set (P → ℝ) :=
  {y | (∀ p, 0 ≤ y p) ∧ ∀ s : Finset P, IsChain (· ≤ ·) (s : Set P) → ∑ q ∈ s, y q ≤ 1}

open Classical in
/-- The largest value of `x` strictly below `p`, or `0` if it is smaller. -/
noncomputable def lowerMax (x : P → ℝ) (p : P) : ℝ :=
  (univ.filter (· < p)).fold max 0 x

/-- Stanley's transfer map from order coordinates to chain coordinates. -/
noncomputable def orderToChain (x : P → ℝ) (p : P) : ℝ :=
  x p - lowerMax x p

open Classical in
/-- The chains all of whose elements lie below `p`. -/
noncomputable def chainsBelow (p : P) : Finset (Finset P) :=
  univ.filter fun s => IsChain (· ≤ ·) (s : Set P) ∧ ∀ q ∈ s, q ≤ p

open Classical in
/-- The inverse transfer map: the largest chain sum among chains below `p`. -/
noncomputable def chainToOrder (y : P → ℝ) (p : P) : ℝ :=
  (chainsBelow p).fold max 0 fun s => ∑ q ∈ s, y q

theorem lowerMax_nonneg (x : P → ℝ) (p : P) : 0 ≤ lowerMax x p := by
  classical
  unfold lowerMax
  exact (le_fold_max _).2 (Or.inl le_rfl)

theorem le_lowerMax (x : P → ℝ) {p q : P} (hqp : q < p) : x q ≤ lowerMax x p := by
  classical
  unfold lowerMax
  exact (le_fold_max _).2 (Or.inr ⟨q, by simpa using hqp, le_rfl⟩)

theorem lowerMax_le_iff (x : P → ℝ) (p : P) (c : ℝ) :
    lowerMax x p ≤ c ↔ 0 ≤ c ∧ ∀ q, q < p → x q ≤ c := by
  classical
  unfold lowerMax
  rw [fold_max_le]
  simp

theorem mem_chainsBelow {p : P} {s : Finset P} :
    s ∈ chainsBelow p ↔ IsChain (· ≤ ·) (s : Set P) ∧ ∀ q ∈ s, q ≤ p := by
  classical
  unfold chainsBelow
  simp

theorem chainToOrder_nonneg (y : P → ℝ) (p : P) : 0 ≤ chainToOrder y p := by
  classical
  unfold chainToOrder
  exact (le_fold_max _).2 (Or.inl le_rfl)

theorem sum_le_chainToOrder (y : P → ℝ) {p : P} {s : Finset P}
    (hs : s ∈ chainsBelow p) : ∑ q ∈ s, y q ≤ chainToOrder y p := by
  classical
  unfold chainToOrder
  exact (le_fold_max _).2 (Or.inr ⟨s, hs, le_rfl⟩)

theorem chainToOrder_le_iff (y : P → ℝ) (p : P) (c : ℝ) :
    chainToOrder y p ≤ c ↔ 0 ≤ c ∧ ∀ s ∈ chainsBelow p, ∑ q ∈ s, y q ≤ c := by
  classical
  unfold chainToOrder
  exact fold_max_le _

omit [Fintype P] in
/-- In a finite chain, a maximal element lies above every other element. -/
theorem lt_of_mem_erase_maximal [DecidableEq P] {s : Finset P} (hs : IsChain (· ≤ ·) (s : Set P))
    {a : P} (ha : Maximal (· ∈ s) a) {q : P} (hq : q ∈ s.erase a) : q < a := by
  obtain ⟨hqa, hqs⟩ := mem_erase.1 hq
  have hle : q ≤ a := by
    rcases hs.total (mem_coe.2 hqs) (mem_coe.2 ha.prop) with h | h
    · exact h
    · exact ha.2 hqs h
  exact lt_of_le_of_ne hle hqa

/-! ### The transfer map lands in the chain polytope -/

/-- The chain sum of the transfer of any `x` is bounded by the lower maximum of
any strict upper bound of the chain. No monotonicity is needed. -/
theorem sum_orderToChain_le_lowerMax (x : P → ℝ) :
    ∀ s : Finset P, IsChain (· ≤ ·) (s : Set P) → ∀ m : P, (∀ q ∈ s, q < m) →
      ∑ q ∈ s, orderToChain x q ≤ lowerMax x m := by
  classical
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro hs m hm
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simpa using lowerMax_nonneg x m
    obtain ⟨a, ha⟩ := s.exists_maximal hne
    have has : a ∈ s := ha.prop
    have hsub : (↑(s.erase a) : Set P) ⊆ ↑s := coe_subset.2 (erase_subset a s)
    have hrest : ∑ q ∈ s.erase a, orderToChain x q ≤ lowerMax x a :=
      ih (s.erase a) (erase_ssubset has) (hs.mono hsub) a
        (fun q hq => lt_of_mem_erase_maximal hs ha hq)
    have htop : x a ≤ lowerMax x m := le_lowerMax x (hm a has)
    have hdef : orderToChain x a = x a - lowerMax x a := rfl
    rw [← add_sum_erase s _ has]
    linarith

/-- The chain sum of the transfer of `x` is at most the largest value of `x`. -/
theorem sum_orderToChain_le_one (x : P → ℝ) (hx : ∀ p, x p ≤ 1) (s : Finset P)
    (hs : IsChain (· ≤ ·) (s : Set P)) : ∑ q ∈ s, orderToChain x q ≤ 1 := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨a, ha⟩ := s.exists_maximal hne
  have has : a ∈ s := ha.prop
  have hsub : (↑(s.erase a) : Set P) ⊆ ↑s := coe_subset.2 (erase_subset a s)
  have hrest : ∑ q ∈ s.erase a, orderToChain x q ≤ lowerMax x a :=
    sum_orderToChain_le_lowerMax x (s.erase a) (hs.mono hsub) a
      (fun q hq => lt_of_mem_erase_maximal hs ha hq)
  have htop := hx a
  have hdef : orderToChain x a = x a - lowerMax x a := rfl
  rw [← add_sum_erase s _ has]
  linarith

theorem orderToChain_nonneg {x : P → ℝ} (hx : x ∈ orderPolytope P) (p : P) :
    0 ≤ orderToChain x p := by
  have h : lowerMax x p ≤ x p :=
    (lowerMax_le_iff x p (x p)).2 ⟨(hx.1 p).1, fun q hq => hx.2 hq.le⟩
  unfold orderToChain
  linarith

theorem orderToChain_mem_chainPolytope {x : P → ℝ} (hx : x ∈ orderPolytope P) :
    orderToChain x ∈ chainPolytope P :=
  ⟨orderToChain_nonneg hx, fun s hs => sum_orderToChain_le_one x (fun p => (hx.1 p).2) s hs⟩

/-- The transfer map is injective on all of `P → ℝ`. -/
theorem orderToChain_injective : Function.Injective (orderToChain (P := P)) := by
  intro x x' h
  funext p
  induction p using WellFoundedLT.induction with
  | ind p ih =>
    have hlow : lowerMax x p = lowerMax x' p := by
      classical
      unfold lowerMax
      exact fold_congr fun q hq => ih q (by simpa using hq)
    have hp := congrFun h p
    unfold orderToChain at hp
    linarith

/-! ### The inverse map -/

/-- The recursion that defines the inverse transfer map. -/
theorem chainToOrder_eq (y : P → ℝ) (hy : ∀ p, 0 ≤ y p) (p : P) :
    chainToOrder y p = y p + lowerMax (chainToOrder y) p := by
  classical
  apply le_antisymm
  · rw [chainToOrder_le_iff]
    refine ⟨add_nonneg (hy p) (lowerMax_nonneg _ p), fun s hs => ?_⟩
    obtain ⟨hsc, hsp⟩ := mem_chainsBelow.1 hs
    -- The sum over `s` is at most `y p` plus the sum over `s.erase p`.
    have hsplit : ∑ q ∈ s, y q ≤ y p + ∑ q ∈ s.erase p, y q := by
      by_cases hp : p ∈ s
      · exact (add_sum_erase s y hp).ge
      · rw [erase_eq_of_notMem hp]
        linarith [hy p]
    have hrest : ∑ q ∈ s.erase p, y q ≤ lowerMax (chainToOrder y) p := by
      have htc : IsChain (· ≤ ·) ((s.erase p : Finset P) : Set P) :=
        hsc.mono (coe_subset.2 (erase_subset p s))
      rcases (s.erase p).eq_empty_or_nonempty with he | hne
      · rw [he, sum_empty]
        exact lowerMax_nonneg _ p
      obtain ⟨a, ha⟩ := (s.erase p).exists_maximal hne
      have hat : a ∈ s.erase p := ha.prop
      obtain ⟨hap, has⟩ := mem_erase.1 hat
      have halt : a < p := lt_of_le_of_ne (hsp a has) hap
      have htbelow : s.erase p ∈ chainsBelow a := by
        refine mem_chainsBelow.2 ⟨htc, fun q hq => ?_⟩
        by_cases hqa : q = a
        · exact hqa.le
        · exact (lt_of_mem_erase_maximal htc ha (mem_erase.2 ⟨hqa, hq⟩)).le
      exact (sum_le_chainToOrder y htbelow).trans (le_lowerMax _ halt)
    linarith
  · have hsingle : y p ≤ chainToOrder y p := by
      have hs : ({p} : Finset P) ∈ chainsBelow p := by
        refine mem_chainsBelow.2 ⟨?_, fun q hq => ?_⟩
        · rw [coe_singleton]
          exact IsChain.singleton
        · exact (mem_singleton.1 hq).le
      simpa using sum_le_chainToOrder y hs
    have hlow : lowerMax (chainToOrder y) p ≤ chainToOrder y p - y p := by
      rw [lowerMax_le_iff]
      refine ⟨by linarith, fun q hqp => ?_⟩
      rw [chainToOrder_le_iff]
      refine ⟨by linarith, fun s hs => ?_⟩
      obtain ⟨hsc, hsq⟩ := mem_chainsBelow.1 hs
      have hpns : p ∉ s := fun hp => (lt_irrefl p) ((hsq p hp).trans_lt hqp)
      have hins : insert p s ∈ chainsBelow p := by
        refine mem_chainsBelow.2 ⟨?_, fun r hr => ?_⟩
        · rw [coe_insert]
          exact hsc.insert fun b hb _ => Or.inr ((hsq b (mem_coe.1 hb)).trans hqp.le)
        · rcases mem_insert.1 hr with rfl | hr
          · exact le_rfl
          · exact (hsq r hr).trans hqp.le
      have h := sum_le_chainToOrder y hins
      rw [sum_insert hpns] at h
      linarith
    linarith

theorem chainToOrder_mem_orderPolytope {y : P → ℝ} (hy : y ∈ chainPolytope P) :
    chainToOrder y ∈ orderPolytope P := by
  refine ⟨fun p => ⟨chainToOrder_nonneg y p, ?_⟩, fun q p hqp => ?_⟩
  · rw [chainToOrder_le_iff]
    exact ⟨zero_le_one, fun s hs => hy.2 s (mem_chainsBelow.1 hs).1⟩
  · rw [chainToOrder_le_iff]
    refine ⟨chainToOrder_nonneg y p, fun s hs => ?_⟩
    obtain ⟨hsc, hsq⟩ := mem_chainsBelow.1 hs
    exact sum_le_chainToOrder y (mem_chainsBelow.2 ⟨hsc, fun r hr => (hsq r hr).trans hqp⟩)

theorem orderToChain_chainToOrder {y : P → ℝ} (hy : y ∈ chainPolytope P) :
    orderToChain (chainToOrder y) = y := by
  funext p
  have h := chainToOrder_eq y hy.1 p
  unfold orderToChain
  linarith

theorem chainToOrder_orderToChain {x : P → ℝ} (hx : x ∈ orderPolytope P) :
    chainToOrder (orderToChain x) = x :=
  orderToChain_injective (orderToChain_chainToOrder (orderToChain_mem_chainPolytope hx))

/-- **Stanley's transfer theorem.** The transfer map is a bijection from the
order polytope onto the chain polytope. -/
theorem orderToChain_bijOn :
    Set.BijOn orderToChain (orderPolytope P) (chainPolytope P) :=
  ⟨fun _ hx => orderToChain_mem_chainPolytope hx,
    orderToChain_injective.injOn,
    fun y hy => ⟨chainToOrder y, chainToOrder_mem_orderPolytope hy,
      orderToChain_chainToOrder hy⟩⟩

theorem image_orderToChain : orderToChain '' orderPolytope P = chainPolytope P :=
  orderToChain_bijOn.image_eq

/-! ### Exact objective transport -/

/-- **Exact objective transport.** Any objective on chain coordinates, read
through the transfer map, takes on the order polytope exactly the values it
takes on the chain polytope. -/
theorem image_comp_orderToChain {β : Type*} (F : (P → ℝ) → β) :
    (F ∘ orderToChain) '' orderPolytope P = F '' chainPolytope P := by
  rw [Set.image_comp, image_orderToChain]

/-- Maximizers correspond exactly under the transfer map, for any objective. -/
theorem isMaxOn_comp_orderToChain_iff {β : Type*} [Preorder β] (F : (P → ℝ) → β)
    (x : P → ℝ) :
    IsMaxOn (F ∘ orderToChain) (orderPolytope P) x ↔
      IsMaxOn F (chainPolytope P) (orderToChain x) := by
  simp only [isMaxOn_iff, Function.comp_apply]
  constructor
  · intro h y hy
    have := h (chainToOrder y) (chainToOrder_mem_orderPolytope hy)
    rwa [orderToChain_chainToOrder hy] at this
  · intro h x' hx'
    exact h _ (orderToChain_mem_chainPolytope hx')

/-- The reverse transport: an objective on order coordinates, read through the
inverse map, has corresponding maximizers on the chain polytope. -/
theorem isMaxOn_comp_chainToOrder_iff {β : Type*} [Preorder β] (G : (P → ℝ) → β)
    (y : P → ℝ) :
    IsMaxOn (G ∘ chainToOrder) (chainPolytope P) y ↔
      IsMaxOn G (orderPolytope P) (chainToOrder y) := by
  simp only [isMaxOn_iff, Function.comp_apply]
  constructor
  · intro h x hx
    have := h (orderToChain x) (orderToChain_mem_chainPolytope hx)
    rwa [chainToOrder_orderToChain hx] at this
  · intro h y' hy'
    exact h _ (chainToOrder_mem_orderPolytope hy')

/-! ### The shape of transported welfare -/

/-- Linear welfare on chain coordinates, read in order coordinates. -/
noncomputable def weightedTransfer (w : P → ℝ) (x : P → ℝ) : ℝ :=
  ∑ p, w p * orderToChain x p

theorem lowerMax_combo_le (x y : P → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p : P) :
    lowerMax (a • x + b • y) p ≤ a * lowerMax x p + b * lowerMax y p := by
  rw [lowerMax_le_iff]
  refine ⟨add_nonneg (mul_nonneg ha (lowerMax_nonneg x p))
    (mul_nonneg hb (lowerMax_nonneg y p)), fun q hq => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_lowerMax x hq) ha)
    (mul_le_mul_of_nonneg_left (le_lowerMax y hq) hb)

/-- With nonnegative weights, transported welfare is concave: averaging two
cumulative profiles never lowers welfare below the average welfare. -/
theorem concaveOn_weightedTransfer (w : P → ℝ) (hw : ∀ p, 0 ≤ w p) :
    ConcaveOn ℝ Set.univ (weightedTransfer w) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
  simp only [weightedTransfer, smul_eq_mul, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro p _
  have hcomb := lowerMax_combo_le x y ha hb p
  have key : a * orderToChain x p + b * orderToChain y p ≤ orderToChain (a • x + b • y) p := by
    simp only [orderToChain, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  calc a * (w p * orderToChain x p) + b * (w p * orderToChain y p)
      = w p * (a * orderToChain x p + b * orderToChain y p) := by ring
    _ ≤ w p * orderToChain (a • x + b • y) p := mul_le_mul_of_nonneg_left key (hw p)

/-- A chamber selects, for each element, either nothing or one element strictly
below it; it records which lower element is taken to attain the maximum. -/
def IsChamber (σ : P → Option P) : Prop :=
  ∀ p q, σ p = some q → q < p

/-- The linear transfer map of a chamber. -/
noncomputable def chamberTransfer (σ : P → Option P) (x : P → ℝ) (p : P) : ℝ :=
  x p - (σ p).elim 0 x

/-- The chamber transfer map is linear. -/
noncomputable def chamberLinearMap (σ : P → Option P) : (P → ℝ) →ₗ[ℝ] (P → ℝ) where
  toFun := chamberTransfer σ
  map_add' x y := by
    funext p
    simp only [chamberTransfer, Pi.add_apply]
    cases σ p with
    | none => simp only [Option.elim_none]; ring
    | some q => simp only [Option.elim_some, Pi.add_apply]; ring
  map_smul' c x := by
    funext p
    simp only [chamberTransfer, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    cases σ p with
    | none => simp only [Option.elim_none]; ring
    | some q => simp only [Option.elim_some, Pi.smul_apply, smul_eq_mul]; ring

omit [PartialOrder P] [Fintype P] in
@[simp]
theorem chamberLinearMap_apply (σ : P → Option P) (x : P → ℝ) :
    chamberLinearMap σ x = chamberTransfer σ x := rfl

theorem orderToChain_le_chamberTransfer {σ : P → Option P} (hσ : IsChamber σ)
    (x : P → ℝ) (p : P) : orderToChain x p ≤ chamberTransfer σ x p := by
  have h : (σ p).elim 0 x ≤ lowerMax x p := by
    cases hp : σ p with
    | none => exact lowerMax_nonneg x p
    | some q => exact le_lowerMax x (hσ p q hp)
  unfold orderToChain chamberTransfer
  linarith

/-- Every chamber map, with nonnegative weights, overstates transported welfare
everywhere: transported welfare lies below each linear chamber welfare map. -/
theorem weightedTransfer_le_chamber (w : P → ℝ) (hw : ∀ p, 0 ≤ w p)
    {σ : P → Option P} (hσ : IsChamber σ) (x : P → ℝ) :
    weightedTransfer w x ≤ ∑ p, w p * chamberTransfer σ x p := by
  unfold weightedTransfer
  exact sum_le_sum fun p _ =>
    mul_le_mul_of_nonneg_left (orderToChain_le_chamberTransfer hσ x p) (hw p)

/-- The lower maximum is attained: either it is `0` or some lower value equals it. -/
theorem lowerMax_eq_zero_or_attained (x : P → ℝ) (p : P) :
    lowerMax x p = 0 ∨ ∃ q, q < p ∧ x q = lowerMax x p := by
  classical
  by_cases h : ∃ q, q < p ∧ lowerMax x p ≤ x q
  · obtain ⟨q, hq, hle⟩ := h
    exact Or.inr ⟨q, hq, le_antisymm (le_lowerMax x hq) hle⟩
  · simp only [not_exists, not_and, not_le] at h
    left
    have hle : lowerMax x p ≤ lowerMax x p := le_rfl
    unfold lowerMax at hle
    rcases (le_fold_max _).1 hle with h0 | ⟨q, hq, hq'⟩
    · exact le_antisymm h0 (lowerMax_nonneg x p)
    · exact absurd hq' (not_le.2 (h q (by simpa using hq)))

/-- Every point lies in a chamber on which the chamber map is exact. -/
theorem exists_exact_chamber (x : P → ℝ) :
    ∃ σ : P → Option P, IsChamber σ ∧ chamberTransfer σ x = orderToChain x := by
  classical
  refine ⟨fun p => if h : ∃ q, q < p ∧ x q = lowerMax x p then some h.choose else none,
    fun p q hp => ?_, ?_⟩
  · dsimp only at hp
    by_cases h : ∃ q, q < p ∧ x q = lowerMax x p
    · rw [dite_eq_left h] at hp
      rw [← Option.some.inj hp]
      exact h.choose_spec.1
    · rw [dite_eq_right h] at hp
      cases hp
  · funext p
    unfold chamberTransfer orderToChain
    dsimp only
    by_cases h : ∃ q, q < p ∧ x q = lowerMax x p
    · rw [dite_eq_left h, Option.elim_some, h.choose_spec.2]
    · rw [dite_eq_right h, Option.elim_none]
      rcases lowerMax_eq_zero_or_attained x p with h0 | h1
      · rw [h0]
      · exact absurd h1 h

/-! ### Falsifiers -/

open Classical in
/-- The indicator of the principal up-set of `a`. -/
noncomputable def upIndicator (a : P) (r : P) : ℝ :=
  if a ≤ r then 1 else 0

omit [Fintype P] in
theorem upIndicator_mem_orderPolytope (a : P) : upIndicator a ∈ orderPolytope P := by
  classical
  refine ⟨fun p => ?_, fun q r hqr => ?_⟩
  · unfold upIndicator
    split_ifs <;> norm_num
  · unfold upIndicator
    by_cases hq : a ≤ q
    · simp [hq, hq.trans hqr]
    · rw [ite_eq_right hq]
      split_ifs <;> norm_num

omit [Fintype P] in
theorem upIndicator_apply_of_le {a r : P} (h : a ≤ r) : upIndicator a r = 1 := by
  classical
  unfold upIndicator
  rw [ite_eq_left h]

omit [Fintype P] in
theorem upIndicator_apply_of_not_le {a r : P} (h : ¬ a ≤ r) : upIndicator a r = 0 := by
  classical
  unfold upIndicator
  rw [ite_eq_right h]

theorem lowerMax_upIndicator_self (b : P) : lowerMax (upIndicator b) b = 0 := by
  refine le_antisymm ((lowerMax_le_iff _ _ _).2 ⟨le_rfl, fun q hq => ?_⟩)
    (lowerMax_nonneg _ _)
  rw [upIndicator_apply_of_not_le (not_le_of_gt hq)]

/-- **Falsifier: chamber linearization doubles the welfare optimum.**
Let `a` and `b` be incomparable and both below `c`. Take welfare `y b + y c`
on chain coordinates; on the chain polytope it is at most `1`, and so is its
transport to the order polytope. Any chamber map that takes `a` as the lower
maximum at `c` is linear and exact on its own chamber, yet as a global welfare
map it reports `2` at the profile `upIndicator b` of the order polytope. -/
theorem chamber_overstates_welfare {a b c : P} (hba : ¬ b ≤ a) (hbc : b < c)
    {σ : P → Option P} (hσ : IsChamber σ) (hσc : σ c = some a) :
    upIndicator b ∈ orderPolytope P ∧
      chamberTransfer σ (upIndicator b) b + chamberTransfer σ (upIndicator b) c = 2 ∧
      (∀ y ∈ chainPolytope P, y b + y c ≤ 1) ∧
      (∀ x ∈ orderPolytope P, orderToChain x b + orderToChain x c ≤ 1) := by
  classical
  have hchainbc : ∀ y ∈ chainPolytope P, y b + y c ≤ 1 := by
    intro y hy
    have hne : b ≠ c := hbc.ne
    have hs : IsChain (· ≤ ·) (({b, c} : Finset P) : Set P) := by
      rw [coe_pair]
      exact IsChain.pair hbc.le
    have h := hy.2 {b, c} hs
    rwa [sum_pair hne] at h
  refine ⟨upIndicator_mem_orderPolytope b, ?_, hchainbc,
    fun x hx => hchainbc _ (orderToChain_mem_chainPolytope hx)⟩
  have hb : chamberTransfer σ (upIndicator b) b = 1 := by
    unfold chamberTransfer
    rw [upIndicator_apply_of_le le_rfl]
    cases hp : σ b with
    | none => simp
    | some q =>
      simp only [Option.elim_some]
      rw [upIndicator_apply_of_not_le (not_le_of_gt (hσ b q hp))]
      norm_num
  have hc : chamberTransfer σ (upIndicator b) c = 1 := by
    unfold chamberTransfer
    rw [hσc, Option.elim_some, upIndicator_apply_of_le hbc.le,
      upIndicator_apply_of_not_le hba]
    norm_num
  rw [hb, hc]
  norm_num

/-- The transported welfare `y b + y c` attains its exact optimum `1` at the
same profile where the chamber map reports `2`. -/
theorem orderToChain_upIndicator_welfare {b c : P} (hbc : b < c) :
    orderToChain (upIndicator b) b + orderToChain (upIndicator b) c = 1 := by
  have hb : orderToChain (upIndicator b) b = 1 := by
    unfold orderToChain
    rw [upIndicator_apply_of_le le_rfl, lowerMax_upIndicator_self]
    norm_num
  have hlow : lowerMax (upIndicator b) c = 1 := by
    refine le_antisymm ((lowerMax_le_iff _ _ _).2 ⟨zero_le_one, fun q _ => ?_⟩) ?_
    · exact ((upIndicator_mem_orderPolytope b).1 q).2
    · have h := le_lowerMax (upIndicator b) hbc
      rwa [upIndicator_apply_of_le le_rfl] at h
  have hc : orderToChain (upIndicator b) c = 0 := by
    unfold orderToChain
    rw [upIndicator_apply_of_le hbc.le, hlow]
    norm_num
  rw [hb, hc]
  norm_num

theorem orderToChain_upIndicator_eq_zero {a c : P} (hac : a < c) :
    orderToChain (upIndicator a) c = 0 := by
  have hlow : lowerMax (upIndicator a) c = 1 := by
    refine le_antisymm ((lowerMax_le_iff _ _ _).2 ⟨zero_le_one, fun q _ => ?_⟩) ?_
    · exact ((upIndicator_mem_orderPolytope a).1 q).2
    · have h := le_lowerMax (upIndicator a) hac
      rwa [upIndicator_apply_of_le le_rfl] at h
  unfold orderToChain
  rw [upIndicator_apply_of_le hac.le, hlow]
  norm_num

/-- At the midpoint of the two up-set profiles, the transfer at the least common
upper bound `c` is `1 / 2`, while it is `0` at both endpoints. -/
theorem orderToChain_midpoint {a b c : P} (hba : ¬ b ≤ a)
    (hac : a < c) (hbc : b < c) (hjoin : ∀ q, a ≤ q → b ≤ q → c ≤ q) :
    orderToChain ((1 / 2 : ℝ) • upIndicator a + (1 / 2 : ℝ) • upIndicator b) c = 1 / 2 := by
  set m := (1 / 2 : ℝ) • upIndicator a + (1 / 2 : ℝ) • upIndicator b with hm
  have hmq : ∀ q, m q = (1 / 2) * upIndicator a q + (1 / 2) * upIndicator b q := by
    intro q
    simp [hm]
  have hmc : m c = 1 := by
    rw [hmq, upIndicator_apply_of_le hac.le, upIndicator_apply_of_le hbc.le]
    norm_num
  have hlow : lowerMax m c = 1 / 2 := by
    refine le_antisymm ((lowerMax_le_iff _ _ _).2 ⟨by norm_num, fun q hq => ?_⟩) ?_
    · rw [hmq]
      by_cases haq : a ≤ q
      · have hbq : ¬ b ≤ q := fun hbq => (not_le_of_gt hq) (hjoin q haq hbq)
        rw [upIndicator_apply_of_le haq, upIndicator_apply_of_not_le hbq]
        norm_num
      · rw [upIndicator_apply_of_not_le haq]
        have h1 : upIndicator b q ≤ 1 := ((upIndicator_mem_orderPolytope b).1 q).2
        linarith
    · have h := le_lowerMax m hac
      rw [hmq, upIndicator_apply_of_le le_rfl, upIndicator_apply_of_not_le hba] at h
      linarith
  unfold orderToChain
  rw [hmc, hlow]
  norm_num

/-- **Falsifier: the transfer map is not affine.** If `b` is not below `a` and
`c` is a least common upper bound of `a` and `b` lying strictly above both, no
affine map agrees with Stanley's transfer map on the order polytope. (The
hypotheses force `a` and `b` to be incomparable.) -/
theorem not_exists_affine_eq_orderToChain {a b c : P} (hba : ¬ b ≤ a)
    (hac : a < c) (hbc : b < c) (hjoin : ∀ q, a ≤ q → b ≤ q → c ≤ q) :
    ¬ ∃ L : (P → ℝ) →ᵃ[ℝ] (P → ℝ), ∀ x ∈ orderPolytope P, L x = orderToChain x := by
  rintro ⟨L, hL⟩
  set m := (1 / 2 : ℝ) • upIndicator a + (1 / 2 : ℝ) • upIndicator b with hm
  have hline : AffineMap.lineMap (upIndicator a) (upIndicator b) (1 / 2 : ℝ) = m := by
    rw [AffineMap.lineMap_apply_module', hm]
    funext q
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have hmem : m ∈ orderPolytope P := by
    refine ⟨fun p => ?_, fun q r hqr => ?_⟩
    · have ha := (upIndicator_mem_orderPolytope a).1 p
      have hb := (upIndicator_mem_orderPolytope b).1 p
      simp only [hm, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
    · have ha := (upIndicator_mem_orderPolytope a).2 hqr
      have hb := (upIndicator_mem_orderPolytope b).2 hqr
      simp only [hm, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
  have h := AffineMap.apply_lineMap L (upIndicator a) (upIndicator b) (1 / 2 : ℝ)
  rw [hline, hL m hmem, hL _ (upIndicator_mem_orderPolytope a),
    hL _ (upIndicator_mem_orderPolytope b), AffineMap.lineMap_apply_module'] at h
  have hc := congrFun h c
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hc
  rw [hm, orderToChain_midpoint hba hac hbc hjoin, orderToChain_upIndicator_eq_zero hac,
    orderToChain_upIndicator_eq_zero hbc] at hc
  norm_num at hc

end MathEconLib.Order
