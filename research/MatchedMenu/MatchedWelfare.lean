import MatchedMenu
import Mathlib.Data.Fintype.Option

open Finset MathEconLib.Probability
noncomputable section
namespace MatchedMenu

variable {I C R Ω : Type} [Fintype C] [Fintype R] [Nonempty C]

/-- A finite optimizer even with arbitrary real factors and arbitrary
    state-dependent fallback values. The observation can pool states. -/
theorem optimal [Fintype I] [Fintype Ω] (R : Type) [Fintype R]
    (μ : FinDist Ω) (signal : Ω → I) (u : Ω → Option C → ℝ) :
    ∃ f : I → Option C, Implements R f ∧
      ∀ g : I → Option C, Implements R g →
        μ.expect (fun s => u s (g (signal s))) ≤ μ.expect (fun s => u s (f (signal s))) := by
  classical
  let S := univ.filter (fun f : I → Option C => Menu R f)
  have ne : S.Nonempty :=
    ⟨fun _ => none, mem_filter.mpr ⟨mem_univ _, ⟨fun _ => Classical.arbitrary C,fun _ _ h => by contradiction⟩⟩⟩
  obtain ⟨f,hf,hm⟩ := exists_max_image S
    (fun f => μ.expect (fun s => u s (f (signal s)))) ne
  exact ⟨f,realize (mem_filter.mp hf).2,fun g hg =>
    hm g (mem_filter.mpr ⟨mem_univ _, compress hg⟩)⟩

/-- On perfectly informative observations, assign each state its own action
    if available, otherwise fall back. -/
def rescue [DecidableEq C] (b : R → C) (c : C) : Option C :=
  if c ∈ univ.image b then some c else none

omit [Nonempty C] in
theorem rescue_implements [DecidableEq C] (b : R → C) :
    Implements R (rescue b) := by
  apply realize
  refine ⟨b,fun c a ha => ?_⟩
  unfold rescue at ha
  split at ha
  · rename_i hc
    obtain ⟨j,_,e⟩ := mem_image.mp hc
    exact ⟨j,e.trans (Option.some.inj ha)⟩
  · contradiction

/-- The welfare of a fixed covered set is exactly its weighted mass.
    An arbitrary factored classifier can be rounded up to such a policy. -/
theorem dominate [DecidableEq C] (μ : FinDist C) (gain : C → ℝ)
    (hg : ∀ c, 0 ≤ gain c) {f : C → Option C} (hf : Implements R f) :
    ∃ b : R → C, Implements R (rescue b) ∧
      μ.expect (fun c => if f c = some c then gain c else 0) ≤
        μ.expect (fun c => if c ∈ univ.image b then gain c else 0) := by
  obtain ⟨b,hb⟩ := compress hf
  refine ⟨b,rescue_implements b,μ.expect_mono _ _ fun c => ?_⟩
  by_cases h : f c = some c
  · obtain ⟨j,hj⟩ := hb c c h
    rw [if_pos h, if_pos (mem_image.mpr ⟨j,mem_univ _,hj⟩)]
  · rw [if_neg h]
    split
    · exact hg c
    · exact le_rfl

omit [Nonempty C] in
theorem hits [DecidableEq C] (b : R → C) (c : C) :
    rescue b c = some c ↔ c ∈ univ.image b := by
  unfold rescue
  split <;> simp_all

theorem count_bound [DecidableEq C] {f : C → Option C} (hf : Implements R f) :
    (univ.filter fun c => f c = some c).card ≤ Fintype.card R := by
  obtain ⟨b,hb⟩ := compress hf
  have hs : (univ.filter fun c => f c = some c) ⊆ univ.image b := by
    intro c hc
    obtain ⟨j,hj⟩ := hb c c (mem_filter.mp hc).2
    exact mem_image.mpr ⟨j,mem_univ _,hj⟩
  exact (card_le_card hs).trans card_image_le

omit [Nonempty C] in
theorem count_attained [DecidableEq C] (b : R → C) (hb : Function.Injective b) :
    Implements R (rescue b) ∧
      (univ.filter fun c => rescue b c = some c).card = Fintype.card R := by
  refine ⟨rescue_implements b, ?_⟩
  have e : (univ.filter fun c => rescue b c = some c) = univ.image b := by
    ext c
    simp only [mem_filter, mem_univ, true_and, hits]
  rw [e, card_image_of_injective _ hb, card_univ]

/-- Two controls are sufficient to separate one component from two. -/
theorem two_controls :
    Implements Bool (fun c : Bool => some c) ∧
    ¬ Implements Unit (fun c : Bool => some c) := by
  constructor
  · exact realize ⟨id,fun i c h => ⟨i, Option.some.inj h⟩⟩
  · intro h
    obtain ⟨b,hb⟩ := compress h
    obtain ⟨⟨⟩,e⟩ := hb false false rfl
    obtain ⟨⟨⟩,g⟩ := hb true true rfl
    exact Bool.false_ne_true (e.symm.trans g)

end MatchedMenu
