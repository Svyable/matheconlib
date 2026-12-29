/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (AI-assisted)
-/
module

public import MathEconLibExamples.Choice.DisasterCapital

/-!
# International disaster reserves

A treaty specifies the states in which each country receives its full bill.
The schedule is fixed before uncertainty resolves. Cash moves after observation.
A departing coalition may either retain this schedule or redesign its own.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.InternationalReserve

open MathEconLib.Probability StockChance DisasterCoverage DisasterCapital

variable {I Ω : Type*} (c : I → Ω → ℝ) (B : I → Set Ω)

open scoped Classical in
/-- Scheduled payment in state w. -/
def bill (i : I) (w : Ω) : ℝ := if w ∈ B i then c i w else 0

/-- Capital sufficient for all states of a fixed treaty. -/
def funds (S : Finset I) : Set ℝ := {b | ∀ w, ∑ i ∈ S, bill c B i w ≤ b}

variable [Fintype Ω] [Nonempty Ω]

/-- Peak joint payment. -/
def peak (S : Finset I) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun w => ∑ i ∈ S, bill c B i w)

theorem peak_least (S : Finset I) : IsLeast (funds c B S) (peak c B S) :=
  ⟨fun w => Finset.le_sup' (f := fun u => ∑ i ∈ S, bill c B i u) (Finset.mem_univ w),
    fun _ h => Finset.sup'_le _ _ (fun w _ => h w)⟩

variable [Fintype I]

/-- Nonnegative contributions, full funding and no cheaper coalition exit. -/
def stable (C : Finset I → ℝ) (x : I → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = C Finset.univ ∧ ∀ S, ∑ i ∈ S, x i ≤ C S

/-- Charge each country its payment in a common peak state. All coalitions
can afford this split if they must preserve the same service schedule. -/
theorem peak_split (hc : ∀ i w, 0 ≤ c i w) :
    ∃ w, stable (peak c B) (fun i => bill c B i w) := by
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun u => ∑ i, bill c B i u)
  exact ⟨w, fun i => by
    change 0 ≤ bill c B i w
    unfold bill
    split
    · exact hc i w
    · exact le_rfl,
    hw.symm, fun S => (peak_least c B S).1 w⟩

variable (ok : I → Set Ω → Prop)

/-- Each member must meet its own standard. Outsider schedules are irrelevant. -/
def costs (S : Finset I) : Set ℝ :=
  {b | ∃ A : I → Set Ω, (∀ i ∈ S, ok i (A i)) ∧ b ∈ funds c A S}

omit [Fintype I] in
theorem minimum [Finite I] (S : Finset I) (hall : ∀ i, ok i Set.univ) :
    ∃ A : I → Set Ω, (∀ i ∈ S, ok i (A i)) ∧
      IsLeast (costs c ok S) (peak c A S) := by
  let T : Set (I → Set Ω) := {A | ∀ i ∈ S, ok i (A i)}
  have ht : T.Nonempty := ⟨fun _ => Set.univ, fun i _ => hall i⟩
  have hf := (Set.toFinite T).image (fun A => peak c A S)
  obtain ⟨_, ⟨A, ha, rfl⟩, hl⟩ := attained (ht.image _) hf
  refine ⟨A, ha, ⟨A, ha, (peak_least c A S).1⟩, ?_⟩
  rintro b ⟨V, hv, hb⟩
  exact (hl ⟨V, hv, rfl⟩).trans ((peak_least c V S).2 hb)

/-- An optimized treaty with a peak split stable against all exits that
keep its promises. The reserve optimum itself permits full redesign. -/
theorem treaty (hc : ∀ i w, 0 ≤ c i w) (hall : ∀ i, ok i Set.univ) :
    ∃ (A : I → Set Ω) (w : Ω), (∀ i, ok i (A i)) ∧
      IsLeast (costs c ok Finset.univ) (peak c A Finset.univ) ∧
      stable (peak c A) (fun i => bill c A i w) := by
  obtain ⟨A, ha, hm⟩ := minimum c ok Finset.univ hall
  obtain ⟨w, hw⟩ := peak_split c A hc
  exact ⟨A, w, fun i => ha i (Finset.mem_univ _), hm, hw⟩

variable (p : FinDist Ω) (D : I → Set Ω) (δ : ℝ) (r x : I → ℝ)

/-- Preserve every previously covered state and meet the conditional target. -/
def standard (i : I) (A : Set Ω) : Prop :=
  (∀ w, c i w ≤ x i → w ∈ A) ∧ service p (D i) A δ (r i)

omit [Fintype I] [Nonempty Ω] in
theorem universal (hu : ∀ i, r i ≤ 1) (i : I) :
    standard c p D δ r x i Set.univ := by
  refine ⟨fun _ _ => Set.mem_univ _, fun q _ => ?_⟩
  rw [Set.inter_univ]
  exact mul_le_of_le_one_left (chance_bounds _ _ _).1 (hu i)

omit [Nonempty Ω] in
/-- The international minimum never exceeds the cost of a compliant
domestic earmark vector. No independence of disasters is needed. -/
theorem domestic_bound {y : I → ℝ} (hp : NoHarmReserve.preserves c x y)
    (hy : ∀ i, y i ∈ amounts c p D δ r i) :
    (∑ i, y i) ∈ costs c (standard c p D δ r x) Finset.univ := by
  refine ⟨fun i => {w | c i w ≤ y i}, fun i _ => ⟨hp i, (hy i).2⟩, fun w =>
    Finset.sum_le_sum fun i _ => ?_⟩
  unfold bill
  split
  · assumption
  · exact (hy i).1

/-- An optimal reserve with a checkable nominal certificate for every
country, preserving all incumbent service even in null states. -/
theorem international (hc : ∀ i w, 0 ≤ c i w) (hd : 0 ≤ δ)
    (hr : ∀ i, 0 < r i) (hu : ∀ i, r i ≤ 1) :
    ∃ (A : I → Set Ω) (w : Ω),
      (∀ i, (∀ u, c i u ≤ x i → u ∈ A i) ∧
        (D i ⊆ A i ∨ r i * mass p (D i) + δ ≤ mass p (D i ∩ A i))) ∧
      IsLeast (costs c (standard c p D δ r x) Finset.univ) (peak c A Finset.univ) ∧
      stable (peak c A) (fun i => bill c A i w) := by
  obtain ⟨A, w, ha, hm, hs⟩ := treaty c _ hc (universal c p D δ r x hu)
  exact ⟨A, w, fun i => ⟨(ha i).1, (exact_test _ _ _ hd (hr i) (hu i)).mp (ha i).2⟩,
    hm, hs⟩

end MathEconLib.Examples.InternationalReserve
