import MatchedWelfare

/-!
# Rounding a free coefficient table

Allow different matches in every class. Each class score reads only its own
coefficient column, is zero on the zero column and is nonnegative on the
given comparator. A cyclic list of menus preserves r/k of correct reward.
-/

open Finset
open scoped Classical
noncomputable section
namespace MatchedMenu

variable {C I J R : Type} [Fintype C] [Fintype R]

def trim (b : R → C) (m : J → C → ℝ) (j : J) (c : C) : ℝ :=
  if c ∈ univ.image b then m j c else 0

omit [Fintype C] in
theorem factor_trim (b : R → C) (hb : Function.Injective b)
    (m : J → C → ℝ) (hm : ∀ j c, 0 ≤ m j c) :
    ∃ (w : R → C → ℝ) (x : J → R → ℝ), (∀ t c, 0 ≤ w t c) ∧
      (∀ j t, 0 ≤ x j t) ∧ trim b m = scores w x := by
  refine ⟨fun t c => if c = b t then 1 else 0,fun j t => m j (b t),
    fun t c => ?_,fun j t => hm j (b t),?_⟩
  · by_cases he : c = b t <;> simp [he]
  funext j c
  unfold trim scores
  split
  · rename_i hc
    obtain ⟨t,_,rfl⟩ := mem_image.mp hc
    rw [sum_eq_single t]
    · simp
    · intro u _ hne
      simp [show b t ≠ b u from fun h => hne (hb h.symm)]
    · simp
  · rename_i hc
    symm
    apply sum_eq_zero
    intro t _
    have ne : c ≠ b t := fun e => hc (mem_image.mpr ⟨t,mem_univ _,e.symm⟩)
    simp [ne]

def evalScore (v : I → C → (J → ℝ) → ℝ) (m : J → C → ℝ) (i : I) (c : C) : ℝ :=
  v i c (fun j => m j c)

theorem preserve (b : R → C) (m : J → C → ℝ) (v : I → C → (J → ℝ) → ℝ)
    (hz : ∀ i c, v i c (fun _ => 0) = 0) (hn : ∀ i c, 0 ≤ evalScore v m i c)
    (i : I) (c : C) (hc : c ∈ univ.image b) (h : Wins (evalScore v m i) c) :
    Wins (evalScore v (trim b m) i) c := by
  have eq : ∀ a ∈ univ.image b, evalScore v (trim b m) i a = evalScore v m i a := by
    intro a ha
    simp [evalScore,trim,ha]
  unfold Wins
  rw [eq c hc]
  refine lt_of_le_of_lt (sum_le_sum ?_) h
  intro a _
  by_cases ha : a ∈ univ.image b
  · exact (eq a ha).le
  · simpa [evalScore,trim,ha,hz] using hn i a

def credit (v : I → C → (J → ℝ) → ℝ) (y : I → C) (g : I → ℝ)
    (m : J → C → ℝ) (i : I) : ℝ :=
  if Wins (evalScore v m i) (y i) then g i else 0

/-- Index the k classes by a finite additive group, for example integers
modulo k. Translate any r distinct classes through all k shifts. -/
theorem rounding [Fintype I] [AddCommGroup C] (b : R → C) (hb : Function.Injective b)
    (m : J → C → ℝ) (hm : ∀ j c, 0 ≤ m j c) (v : I → C → (J → ℝ) → ℝ)
    (hz : ∀ i c, v i c (fun _ => 0) = 0) (hn : ∀ i c, 0 ≤ evalScore v m i c)
    (y : I → C) (g : I → ℝ) (hg : ∀ i, 0 ≤ g i) :
    ∃ (w : R → C → ℝ) (x : J → R → ℝ), (∀ t c, 0 ≤ w t c) ∧ (∀ j t, 0 ≤ x j t) ∧
      (Fintype.card R : ℝ) * ∑ i, credit v y g m i ≤
      (Fintype.card C : ℝ) * ∑ i, credit v y g (scores w x) i := by
  let B : C → R → C := fun a t => a + b t
  have inj : ∀ a, Function.Injective (B a) :=
    fun _ _ _ h => hb (add_left_cancel h)
  let W := fun a i => credit v y g (trim (B a) m) i
  have nonneg : ∀ a i, 0 ≤ W a i := by
    intro a i
    unfold W credit
    split
    · exact hg i
    · exact le_rfl
  have row : ∀ i, (Fintype.card R : ℝ) * credit v y g m i ≤ ∑ a, W a i := by
    intro i
    by_cases h : Wins (evalScore v m i) (y i)
    · let shifts := fun t => y i - b t
      have hs : Function.Injective shifts := by
        intro t u he
        have hneg : -b t = -b u := add_left_cancel (show y i + -b t = y i + -b u by
          simpa only [shifts,sub_eq_add_neg] using he)
        exact hb (neg_injective hneg)
      calc
        _ = ∑ _a ∈ univ.image shifts, credit v y g m i := by
          rw [sum_const,card_image_of_injective _ hs,card_univ,nsmul_eq_mul]
        _ ≤ ∑ a ∈ univ.image shifts, W a i := by
          apply sum_le_sum
          intro a ha
          obtain ⟨t,_,rfl⟩ := mem_image.mp ha
          have hy : y i ∈ univ.image (B (shifts t)) :=
            mem_image.mpr ⟨t,mem_univ _,sub_add_cancel _ _⟩
          have good := preserve _ m v hz hn i _ hy h
          simp [W,credit,good,h]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun a _ _ => nonneg a i)
    · simp only [credit,h,↓reduceIte,mul_zero]
      exact sum_nonneg fun a _ => nonneg a i
  obtain ⟨a,_,best⟩ := exists_max_image univ (fun a => ∑ i, W a i) univ_nonempty
  obtain ⟨w,x,hw,hx,e⟩ := factor_trim (B a) (inj a) m hm
  refine ⟨w,x,hw,hx,?_⟩
  rw [← e,mul_sum]
  refine (sum_le_sum (fun i _ => row i)).trans ?_
  rw [sum_comm]
  calc
    _ ≤ ∑ _d : C, ∑ i, W a i := sum_le_sum best
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

/-- Tight family. Control i reads feature i in every class, with target i.
Even without specifying a decoder the number of strict hits is bounded. -/
theorem diagonal [Nonempty C] (w : R → C → ℝ) (x : C → R → ℝ)
    (hw : ∀ t c, 0 ≤ w t c) (hx : ∀ j t, 0 ≤ x j t) :
    (univ.filter fun c => Wins (scores w x c) c).card ≤ Fintype.card R := by
  have nn : ∀ i a, 0 ≤ scores w x i a := fun i a =>
    sum_nonneg fun t _ => mul_nonneg (hx i t) (hw t a)
  have hh : ∀ i, ∃ d : Option C, ∀ c, d = some c ↔ Wins (scores w x i) c := by
    intro i
    by_cases he : ∃ a, Wins (scores w x i) a
    · obtain ⟨a,ha⟩ := he
      refine ⟨some a,fun c => ⟨fun e => ?_,fun h => congrArg some (unique (nn i) ha h)⟩⟩
      rw [← Option.some.inj e]
      exact ha
    · exact ⟨none,fun c => ⟨fun h => by contradiction,fun h => (he ⟨c,h⟩).elim⟩⟩
  choose f hf using hh
  have hi : Implements R f := ⟨w,x,hw,hx,hf⟩
  simpa only [hf] using count_bound hi

end MatchedMenu
