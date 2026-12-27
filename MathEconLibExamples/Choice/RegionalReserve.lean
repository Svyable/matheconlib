/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (AI-assisted)
-/
module

public import MathEconLibExamples.Choice.StockChance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The price of earmarking emergency reserves

One joint law covers all regions. The pooled fund pays after observation.
Earmarks must be chosen once, before observing stock or selecting a law.
Uses StockChance and the FinDist TV results of Sven Benson and Bo Cowgill.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.RegionalReserve

open MathEconLib.Probability StockChance

variable {I Ω : Type*} [Fintype I] [Fintype Ω]
variable (c : I → Ω → ℝ) (p : FinDist Ω) (δ t : ℝ)

/-- The aggregate bill must fit the precommitted reserve. -/
def pooled : Set ℝ :=
  robust (fun b w => ∑ i, c i w ≤ b) (Set.Ici 0) p δ t

/-- A single nonnegative vector must cover all regional bills jointly
with the required probability throughout the ambiguity set. -/
def fixedFunds : Set ℝ :=
  {b | ∃ x : I → ℝ, (∀ i, 0 ≤ x i) ∧ (∑ i, x i) ≤ b ∧
    b ∈ robust (fun _ w => ∀ i, c i w ≤ x i) (Set.Ici 0) p δ t}

variable {δ t b : ℝ}

theorem relax (h : b ∈ fixedFunds c p δ t) : b ∈ pooled c p δ t := by
  obtain ⟨x, _, hx, hb, h⟩ := h
  refine ⟨hb, fun q hq => (h q hq).trans (q.expect_mono _ _ ?_)⟩
  intro w
  unfold score
  split
  · rename_i hw
    have hs : ∑ i, c i w ≤ b := (Finset.sum_le_sum fun i _ => hw i).trans hx
    simp [hs]
  · split <;> simp

/-- Earmarking the pooled amount in each region covers every pooled success. -/
theorem replicate (hc : ∀ i w, 0 ≤ c i w) (h : b ∈ pooled c p δ t) :
    (Fintype.card I : ℝ) * b ∈ fixedFunds c p δ t := by
  have hb : 0 ≤ b := h.1
  refine ⟨fun _ => b, fun _ => hb, by simp, mul_nonneg (Nat.cast_nonneg _) hb, ?_⟩
  intro q hq
  refine (h.2 q hq).trans (q.expect_mono _ _ ?_)
  intro w
  unfold score
  split
  · rename_i hw
    have hs : ∀ i, c i w ≤ b := fun i =>
      (Finset.single_le_sum (f := fun j => c j w) (fun j _ => hc j w)
        (Finset.mem_univ i)).trans hw
    simp [hs]
  · split <;> simp

theorem price_bound (hc : ∀ i w, 0 ≤ c i w) {a : ℝ}
    (hp : IsLeast (pooled c p δ t) a) (hf : IsLeast (fixedFunds c p δ t) b) :
    a ≤ b ∧ b ≤ (Fintype.card I : ℝ) * a :=
  ⟨hp.2 (relax c p hf.1), hf.2 (replicate c p hc hp.1)⟩

open scoped Classical in
/-- One unit of emergency spending in exactly one region. -/
def shock (i w : I) : ℝ := if i = w then 1 else 0

variable (d : FinDist I)

/-- The pooled optimum is one at any positive confidence up to one. -/
theorem one_unit (hd : 0 ≤ δ) (ht : 0 < t) (hu : t ≤ 1) :
    IsLeast (pooled shock d δ t) 1 := by
  classical
  have bill (w : I) : ∑ i, shock i w = 1 := by simp [shock]
  constructor
  · apply (robust_iff _ _ d hd ht hu).mpr
    exact ⟨zero_le_one, Or.inl fun w => (bill w).le⟩
  · intro a ha
    by_contra! h
    have bad := ha.2 d (by simpa [FinDist.tv])
    have hz : score (fun y (w : I) => ∑ i, shock i w ≤ y) a = fun _ => 0 := by
      funext w
      simp [score, bill, h.not_ge]
    rw [chance, hz, FinDist.expect_const] at bad
    exact ht.not_ge bad

/-- At high confidence every region needs its own unit, even when its
nominal probability is zero. This attains the cardinality factor. -/
theorem sharp (hd : 0 ≤ δ) (ht : 0 < t) (hu : t ≤ 1) (hh : 1 < t + δ) :
    IsLeast (fixedFunds shock d δ t) (Fintype.card I : ℝ) := by
  constructor
  · simpa using replicate shock d (by intros; unfold shock; split <;> norm_num)
      (one_unit d hd ht hu).1
  · rintro a ⟨x, _, hx, ha⟩
    rw [robust_above_one _ _ d hd ht hu hh] at ha
    have h : ∀ i, 1 ≤ x i := fun i => by simpa [shock] using ha.2 i i
    have hl := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
    simpa using hl.trans hx

/-- Exact discrete reduction. Fractional earmarks cannot outperform choosing
a subset of regions to fund fully. The subset is fixed before the shock. -/
theorem cover_iff :
    b ∈ fixedFunds shock d δ t ↔ ∃ S : Finset I, (S.card : ℝ) ≤ b ∧
      b ∈ robust (fun _ w => w ∈ S) (Set.Ici 0) d δ t := by
  classical
  constructor
  · rintro ⟨x, hx, hb, ha⟩
    let S := Finset.univ.filter fun i => 1 ≤ x i
    have mem (w : I) : w ∈ S ↔ 1 ≤ x w := by simp [S]
    have eqv (w : I) : (∀ i, shock i w ≤ x i) ↔ w ∈ S := by
      rw [mem]
      constructor
      · intro h
        simpa [shock] using h w
      · intro h i
        by_cases hi : i = w
        · simpa [shock, hi]
        · simp [shock, hi, hx]
    refine ⟨S, ?_, ?_⟩
    · have hl := Finset.sum_le_sum (s := S) (fun i hi => (mem i).mp hi)
      have hs : ∑ i ∈ S, x i ≤ ∑ i, x i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hx i)
      simpa using hl.trans (hs.trans hb)
    · simpa only [robust, eqv] using ha
  · rintro ⟨S, hb, ha⟩
    let x := fun i => if i ∈ S then (1 : ℝ) else 0
    have eqv (w : I) : (∀ i, shock i w ≤ x i) ↔ w ∈ S := by
      constructor
      · intro h
        by_contra hw
        have hw0 := h w
        norm_num [shock, x, hw] at hw0
      · intro hw i
        by_cases hi : i = w
        · simp [x, shock, hi, hw]
        · simp [x, shock, hi]; split <;> norm_num
    refine ⟨x, fun i => by unfold x; split <;> norm_num, ?_, ?_⟩
    · simpa [x, ← Finset.sum_filter] using hb
    · simpa only [robust, eqv] using ha

/-- Under equal shock probabilities the target becomes a count of regions. -/
theorem uniform_iff [Nonempty I] (hd : 0 ≤ δ) (ht : 0 < t) (hu : t + δ ≤ 1) :
    b ∈ fixedFunds (shock (I := I)) FinDist.uniform δ t ↔
      ∃ k : ℕ, k ≤ Fintype.card I ∧ (k : ℝ) ≤ b ∧
        (t + δ) * Fintype.card I ≤ (k : ℝ) := by
  classical
  have hn : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have mass (S : Finset I) :
      chance (fun _ w => w ∈ S) FinDist.uniform b =
        (S.card : ℝ) / Fintype.card I := by
    simp [chance, FinDist.expect, score, smul_eq_mul,
      div_eq_mul_inv]
  rw [cover_iff]
  constructor
  · rintro ⟨S, hb, h⟩
    rw [robust_eq_shift _ _ _ hd ht hu] at h
    exact ⟨S.card, Finset.card_le_univ _, hb, (le_div_iff₀ hn).mp
      (by rw [← mass]; exact h.2)⟩
  · rintro ⟨k, hk, hb, hm⟩
    obtain ⟨S, _, he⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset I)) (n := k) (by simpa)
    refine ⟨S, by simpa [he], ?_⟩
    rw [robust_eq_shift _ _ _ hd ht hu]
    exact ⟨(Nat.cast_nonneg k).trans hb, by rw [mass, he]; exact (le_div_iff₀ hn).mpr hm⟩

/-- An integer k is the exact reserve when the adjusted target falls in
the interval (k-1,k] in units of regional probability mass. -/
theorem uniform_least [Nonempty I] (hd : 0 ≤ δ) (ht : 0 < t) (hu : t + δ ≤ 1)
    {k : ℕ} (hk : k ≤ Fintype.card I)
    (hl : (k : ℝ) - 1 < (t + δ) * Fintype.card I)
    (hr : (t + δ) * Fintype.card I ≤ (k : ℝ)) :
    IsLeast (fixedFunds (shock (I := I)) FinDist.uniform δ t) (k : ℝ) := by
  refine ⟨(uniform_iff hd ht hu).mpr ⟨k, hk, le_rfl, hr⟩, ?_⟩
  intro a ha
  obtain ⟨j, _, hj, h⟩ := (uniform_iff hd ht hu).mp ha
  have hkj : k ≤ j := by
    by_contra! hlt
    have hh : (j : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith
  exact le_trans (by exact_mod_cast hkj) hj

open SharedMealDiet SharedMeal DietPrices

omit [Fintype Ω] in
/-- A pooled grant can finance regional shared meals after stock observation
exactly when it covers the sum of the regional certified shortfalls. Local
cash stays local. Each region uses its own physical inventory. -/
theorem meal_transfer_iff {J K F : Type*} [Fintype J] [Nonempty J] [Fintype K]
    [Fintype F]
    (m : I → Market Ω J K F) (w : Ω) (cash : I → ℝ)
    (x : I → F → ℝ) (y : I → K → ℝ) (z : I → F → ℝ)
    (hs : ∀ i j, 0 < (m i).share j)
    (hm : ∀ i, Match (m i).yieldMatrix (requiredTotal (m i).share (m i).need)
      ((m i).stock w) (m i).price (x i) (y i) (z i)) :
    (∃ g : I → ℝ, (∑ i, g i) ≤ b ∧ ∀ i, SeasonalNutrition.Access
      (commonMenu (m i).yieldMatrix (m i).share (m i).need ((m i).stock w))
      (dotProduct (m i).price) (cash i) (g i)) ↔
    ∑ i, max 0 (dotProduct (m i).price (x i) - cash i) ≤ b := by
  constructor
  · rintro ⟨g, hg, ha⟩
    exact (Finset.sum_le_sum fun i _ =>
      (access_iff_matched _ _ _ _ _ _ _ _ _ _ (hs i) (hm i)).mp (ha i)).trans hg
  · intro h
    exact ⟨_, h, fun i =>
      (access_iff_matched _ _ _ _ _ _ _ _ _ _ (hs i) (hm i)).mpr le_rfl⟩

/-- Four equally likely regional shocks. A radius of one eighth changes
a 75 percent target from three earmarks to four. -/
theorem four_regions :
    IsLeast (fixedFunds (shock (I := Fin 4)) FinDist.uniform 0 (3 / 4)) 3 ∧
    IsLeast (fixedFunds (shock (I := Fin 4)) FinDist.uniform (1 / 8) (3 / 4)) 4 ∧
    IsLeast (pooled (shock (I := Fin 4)) FinDist.uniform (1 / 8) (3 / 4)) 1 := by
  refine ⟨?_, ?_, one_unit _ (by norm_num) (by norm_num) (by norm_num)⟩
  · convert uniform_least (I := Fin 4) (k := 3) (δ := 0) (t := 3 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) using 1
  · convert uniform_least (I := Fin 4) (k := 4) (δ := 1 / 8) (t := 3 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) using 1

end MathEconLib.Examples.RegionalReserve
