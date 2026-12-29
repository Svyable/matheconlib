/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (AI-assisted)
-/
module

public import MathEconLib.Probability.FinDist.DecisionRobustness
public import MathEconLibExamples.Choice.SharedMealDiet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Chance budgets for shared meals under stock disruption

Fix the budget before observing stock. The recourse event permits a purchase
after observation. The committed event tests one preselected basket. The law
can change, while the event, prices and admissible budgets remain fixed.

Uses Sven Hardy Benson's decision margin (#302) and shared diet bridge (#304),
including Sven Benson and Bo Cowgill's TV bound (#804). Abstract units only.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.StockChance

open MathEconLib.Probability SharedMealDiet SharedMeal SeasonalNutrition DietPrices

variable {Ω I K F : Type*}

/-- A stock experiment with fixed yields, portions, needs and prices. -/
structure Market (Ω I K F : Type*) where
  yieldMatrix : Matrix K F ℝ
  share : I → ℝ
  need : I → K → ℝ
  price : F → ℝ
  stock : Ω → F → ℝ

namespace Market

variable [Fintype F] (m : Market Ω I K F)

/-- The entire budget is chosen first. A basket may depend on observed stock. -/
def access (b : ℝ) (w : Ω) : Prop :=
  Access (commonMenu m.yieldMatrix m.share m.need (m.stock w)) (dotProduct m.price) 0 b

/-- Precommit to the particular basket x, before stock is revealed. -/
def committed (x : F → ℝ) (b : ℝ) (w : Ω) : Prop :=
  0 ≤ b ∧ x ∈ commonMenu m.yieldMatrix m.share m.need (m.stock w) ∧ dotProduct m.price x ≤ b

theorem access_iff (b : ℝ) (w : Ω) :
    m.access b w ↔ ∃ x, m.committed x b w := by
  simp only [access, Access, committed, zero_add, exists_and_left]

theorem access_mono {a b : ℝ} (hab : a ≤ b) (w : Ω) (ha : m.access a w) :
    m.access b w := by
  obtain ⟨ha, x, hx, hc⟩ := ha
  exact ⟨ha.trans hab, x, hx, hc.trans (add_le_add_right hab _)⟩

/-- The event can equivalently be evaluated by a matched least-cost certificate.
An empty menu supplies no certificate, regardless of cash. -/
theorem access_iff_certificate [Fintype I] [Nonempty I] [Fintype K]
    (hs : ∀ i, 0 < m.share i) (hc : ∀ f, 0 ≤ m.price f) (b : ℝ) (w : Ω) :
    m.access b w ↔ ∃ x p q,
      Match m.yieldMatrix (requiredTotal m.share m.need) (m.stock w) m.price x p q ∧
      max 0 (dotProduct m.price x) ≤ b := by
  constructor
  · intro h
    obtain ⟨_, y, hy, _⟩ := id h
    obtain ⟨x, p, q, _, hm, _⟩ :=
      common_attains _ _ _ (m.stock w) _ hs hc ⟨y, hy⟩
    exact ⟨x, p, q, hm, by
      simpa only [sub_zero] using (access_iff_matched _ _ _ _ _ _ _ _ 0 b hs hm).mp h⟩
  · rintro ⟨x, p, q, hm, hb⟩
    exact (access_iff_matched _ _ _ _ _ _ _ _ 0 b hs hm).mpr (by simpa only [sub_zero])

end Market

variable [Fintype Ω] (E : ℝ → Ω → Prop) (B : Set ℝ) (p q : FinDist Ω)

open scoped Classical in
/-- The same event kernel is used at both laws. -/
def score (b : ℝ) (w : Ω) : ℝ := if E b w then 1 else 0

omit [Fintype Ω] in
theorem score_bounds (b : ℝ) (w : Ω) : 0 ≤ score E b w ∧ score E b w ≤ 1 := by
  unfold score
  split <;> simp

/-- Probability of success with a particular ex ante budget. -/
def chance (b : ℝ) : ℝ := p.expect (score E b)

theorem chance_bounds (b : ℝ) : 0 ≤ chance E p b ∧ chance E p b ≤ 1 := by
  refine ⟨p.expect_nonneg _ (fun w => (score_bounds E b w).1), ?_⟩
  exact (p.expect_mono _ (fun _ => (1 : ℝ)) (fun w => (score_bounds E b w).2)).trans_eq
    (p.expect_const 1)

theorem chance_mono (h : ∀ {a b}, a ≤ b → ∀ w, E a w → E b w) :
    Monotone (chance E p) := by
  intro a b hab
  apply p.expect_mono
  intro w
  unfold score
  split
  · rename_i ha
    simp [h hab w ha]
  · split <;> simp

/-- Allowed amounts meeting an inclusive confidence target. -/
def eligible (t : ℝ) : Set ℝ := {b | b ∈ B ∧ t ≤ chance E p b}

/-- Amounts that meet the target simultaneously throughout a TV ball. -/
def robust (δ t : ℝ) : Set ℝ :=
  {b | b ∈ B ∧ ∀ r : FinDist Ω, p.tv r ≤ δ → t ≤ chance E r b}

variable {δ t a b c : ℝ}

theorem safe (hδ : p.tv q ≤ δ) (h : t + δ ≤ chance E p b) : t ≤ chance E q b :=
  p.expect_ge_of_tv_margin q _ (score_bounds E b) hδ h

/-- A planner may only have matching price certificates in some scenarios.
It suffices to certify a set of nominal mass at least t + δ. No coverage
assumption is made outside it. The amount b is constant across all states. -/
theorem safe_of_matches [Fintype I] [Nonempty I] [Fintype K] [Fintype F]
    (m : Market Ω I K F) (hs : ∀ i, 0 < m.share i) (hc : ∀ f, 0 ≤ m.price f)
    (hδ : p.tv q ≤ δ) (h : t + δ ≤ chance E p b)
    (cert : ∀ w, E b w → ∃ x y z,
      Match m.yieldMatrix (requiredTotal m.share m.need) (m.stock w) m.price x y z ∧
      max 0 (dotProduct m.price x) ≤ b) :
    t ≤ chance m.access q b := by
  refine (safe E p q hδ h).trans (q.expect_mono _ _ ?_)
  intro w
  by_cases hw : E b w
  · have ha := (m.access_iff_certificate hs hc b w).mpr (cert w hw)
    simp [score, hw, ha]
  · have hz : score E b w = 0 := by simp [score, hw]
    rw [hz]
    exact (score_bounds m.access b w).1

theorem shifted_subset : eligible E B p (t + δ) ⊆ robust E B p δ t :=
  fun _ h => ⟨h.1, fun r hr => safe E p r hr h.2⟩

/-- The lower shift follows by reversing the laws. No inversion of a continuous
probability function and no Lipschitz assumption on money are needed. -/
theorem lower_subset (hδ : p.tv q ≤ δ) :
    eligible E B q t ⊆ eligible E B p (t - δ) := by
  intro x hx
  refine ⟨hx.1, safe E q p (δ := δ) (by rw [FinDist.tv_comm]; exact hδ) ?_⟩
  simpa only [sub_add_cancel] using hx.2

/-- A bracket for arbitrary fixed budget sets, conditional on attainment. -/
theorem bracket (hδ : p.tv q ≤ δ)
    (lo : IsLeast (eligible E B p (t - δ)) a)
    (actual : IsLeast (eligible E B q t) b)
    (hi : IsLeast (eligible E B p (t + δ)) c) :
    a ≤ b ∧ b ≤ c :=
  ⟨lo.2 (lower_subset E B p q hδ actual.1),
    actual.2 ⟨hi.1.1, safe E p q hδ hi.1.2⟩⟩

/-- For a finite family a witness is exactly what is needed for attainment. -/
theorem attained {S : Set ℝ} (hne : S.Nonempty) (hf : S.Finite) :
    ∃ x, IsLeast S x := by
  classical
  have h : hf.toFinset.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, hf.mem_toFinset.mpr hx⟩
  exact ⟨_, hf.mem_toFinset.mp (Finset.min'_mem _ h),
    fun _ hx => Finset.min'_le _ _ (hf.mem_toFinset.mpr hx)⟩

/-- On a finite grid one feasible upper shift suffices for all four minima.
The same robust budget works for every law in the ball. -/
theorem finite_bracket (hf : B.Finite) (hδ : p.tv q ≤ δ)
    (hhi : (eligible E B p (t + δ)).Nonempty) :
    ∃ l x r u, IsLeast (eligible E B p (t - δ)) l ∧ IsLeast (eligible E B q t) x ∧
      IsLeast (robust E B p δ t) r ∧ IsLeast (eligible E B p (t + δ)) u ∧
      l ≤ x ∧ x ≤ r ∧ r ≤ u := by
  have hu := shifted_subset E B p (δ := δ) (t := t)
  have hr : robust E B p δ t ⊆ eligible E B q t :=
    fun _ h => ⟨h.1, h.2 q hδ⟩
  have hl := lower_subset E B p q (t := t) hδ
  obtain ⟨u, U⟩ := attained hhi (hf.subset fun _ h => h.1)
  obtain ⟨r, R⟩ := attained (hhi.mono hu) (hf.subset fun _ h => h.1)
  obtain ⟨x, X⟩ := attained ((hhi.mono hu).mono hr) (hf.subset fun _ h => h.1)
  obtain ⟨l, L⟩ := attained (((hhi.mono hu).mono hr).mono hl) (hf.subset fun _ h => h.1)
  exact ⟨l, x, r, u, L, X, R, U, L.2 (hl X.1), X.2 (hr R.1), R.2 (hu U.1)⟩

theorem below_zero (ht : t ≤ 0) : eligible E B p t = B :=
  Set.ext fun x => ⟨fun h => h.1, fun hx => ⟨hx, ht.trans (chance_bounds E p x).1⟩⟩

theorem above_one (ht : 1 < t) : ¬ (eligible E B p t).Nonempty := by
  rintro ⟨x, _, hx⟩
  exact ht.not_ge (hx.trans (chance_bounds E p x).2)

/-- For recourse with a largest allowed amount this also detects infeasibility
inside the unit interval, including stockouts that no budget can fix. -/
theorem feasible_iff_cap [Fintype F] (m : Market Ω I K F) (h : IsGreatest B c) :
    (eligible m.access B p t).Nonempty ↔ t ≤ chance m.access p c := by
  constructor
  · rintro ⟨x, hx, ht⟩
    exact ht.trans (chance_mono m.access p m.access_mono (h.2 hx))
  · exact fun ht => ⟨c, h.1, ht⟩


/-- Move exactly d probability from successes to one failing scenario.
That scenario may have zero nominal probability. -/
theorem move_payoff {w : Ω} (hw : ¬ E b w) {d : ℝ} (hd : 0 ≤ d)
    (hle : d ≤ chance E p b)
    (g : Ω → ℝ) (rate : ℝ) (hvalue : ∀ i, E b i → g i = rate) (hwg : g w = 0) :
    ∃ r : FinDist Ω, p.tv r = d ∧ r.expect g = p.expect g - d * rate := by
  classical
  by_cases hz : d = 0
  · subst d
    exact ⟨p, by simp [FinDist.tv], by simp⟩
  have hp := (lt_of_le_of_ne hd (Ne.symm hz)).trans_le hle
  let k := d / chance E p b
  have hk : 0 ≤ k := div_nonneg hd hp.le
  have hk' : k ≤ 1 := (div_le_iff₀ hp).mpr (by simpa)
  let take := fun i => k * (p.pmf i * score E b i)
  let give := fun i => if i = w then d else 0
  have ht (i) : 0 ≤ take i :=
    mul_nonneg hk (mul_nonneg (p.nonneg i) (score_bounds E b i).1)
  have hg (i) : 0 ≤ give i := by unfold give; split <;> simp [hd]
  have st : ∑ i, take i = d := by
    simp only [take, ← Finset.mul_sum]
    change k * chance E p b = d
    exact div_mul_cancel₀ _ hp.ne'
  have sg : ∑ i, give i = d := by simp [give]
  let r : FinDist Ω := ⟨fun i => p.pmf i - take i + give i, fun i => by
    apply add_nonneg _ (hg i)
    apply sub_nonneg.mpr
    exact (mul_le_of_le_one_left
      (mul_nonneg (p.nonneg i) (score_bounds E b i).1) hk').trans
        (mul_le_of_le_one_right (p.nonneg i) (score_bounds E b i).2),
    by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, st, sg, p.sum_one, sub_add_cancel]⟩
  have mass (i) : r.pmf i = p.pmf i - take i + give i := rfl
  refine ⟨r, ?_, ?_⟩
  · have step (i) : |p.pmf i - r.pmf i| = take i + give i := by
      rw [mass]
      by_cases hi : i = w
      · subst i
        simp [take, score, hw, give, abs_of_nonneg hd]
      · have h0 : give i = 0 := ite_eq_right hi
        rw [h0, add_zero, add_zero, sub_sub_cancel, abs_of_nonneg (ht i)]
    simp only [FinDist.tv, step, Finset.sum_add_distrib, st, sg]
    linarith
  · have step (i) : r.pmf i * g i = p.pmf i * g i - take i * rate := by
      rw [mass]
      by_cases hi : E b i
      · have hne : i ≠ w := fun he => hw (he ▸ hi)
        simp [give, hne, hvalue i hi, sub_mul]
      · by_cases he : i = w
        · subst i
          simp [take, score, hw, hwg]
        · simp [take, score, hi, give, he]
    simp only [FinDist.expect, smul_eq_mul, step, Finset.sum_sub_distrib, ← Finset.sum_mul, st]

/-- Move exactly d probability from successes to one failing scenario.
That scenario may have zero nominal probability. -/
theorem move_to_failure {w : Ω} (hw : ¬ E b w) {d : ℝ} (hd : 0 ≤ d)
    (hle : d ≤ chance E p b) :
    ∃ r : FinDist Ω, p.tv r = d ∧ chance E r b = chance E p b - d := by
  simpa only [chance, mul_one] using
    move_payoff E p hw hd hle (score E b) 1 (fun i hi => by simp [score, hi])
      (by simp [score, hw])

/-- Exact robust test for positive confidence. Full scenario coverage is the
only exception to the nominal margin, even when the shifted target exceeds one. -/
theorem robust_iff (hδ : 0 ≤ δ) (ht : 0 < t) (ht' : t ≤ 1) :
    b ∈ robust E B p δ t ↔ b ∈ B ∧ ((∀ w, E b w) ∨ t + δ ≤ chance E p b) := by
  constructor
  · intro h
    refine ⟨h.1, or_iff_not_imp_left.mpr ?_⟩
    intro hfail
    obtain ⟨w, hw⟩ := not_forall.mp hfail
    obtain ⟨r, hr, hc⟩ := move_to_failure E p hw
      (le_min hδ (chance_bounds E p b).1) (min_le_right _ _)
    have htr := h.2 r (hr.le.trans (min_le_left _ _))
    rw [hc] at htr
    rcases le_total δ (chance E p b) with hl | hl
    · rw [min_eq_left hl] at htr
      linarith
    · rw [min_eq_right hl, sub_self] at htr
      exact (ht.not_ge htr).elim
  · rintro ⟨hb, hall | hm⟩
    · refine ⟨hb, fun r _ => ?_⟩
      have he : score E b = fun _ => 1 := funext fun w => ite_eq_left (hall w)
      rwa [chance, he, FinDist.expect_const]
    · exact shifted_subset E B p ⟨hb, hm⟩

/-- In the ordinary range the sufficient upper shift is also necessary. -/
theorem robust_eq_shift (hδ : 0 ≤ δ) (ht : 0 < t) (hu : t + δ ≤ 1) :
    robust E B p δ t = eligible E B p (t + δ) := by
  refine Set.Subset.antisymm (fun b hb => ?_) (shifted_subset E B p)
  obtain ⟨hB, hall | hm⟩ := (robust_iff E B p hδ ht (by linarith)).mp hb
  · have he : score E b = fun _ => 1 := funext fun w => ite_eq_left (hall w)
    exact ⟨hB, by rwa [chance, he, FinDist.expect_const]⟩
  · exact ⟨hB, hm⟩

/-- Beyond one only success in every scenario can establish robustness. -/
theorem robust_above_one (hδ : 0 ≤ δ) (ht : 0 < t) (ht' : t ≤ 1) (hu : 1 < t + δ) :
    robust E B p δ t = {x | x ∈ B ∧ ∀ w, E x w} := by
  ext x
  rw [robust_iff E B p hδ ht ht']
  exact and_congr_right fun _ => or_iff_left (hu.not_ge ∘ fun h =>
    h.trans (chance_bounds E p x).2)

theorem robust_nonpos (ht : t ≤ 0) : robust E B p δ t = B :=
  Set.ext fun x => ⟨fun h => h.1, fun hx =>
    ⟨hx, fun r _ => ht.trans (chance_bounds E r x).1⟩⟩

/-- At a positive attainable shift the worst-case least budget is exactly
the upper endpoint. No finiteness of the budget set is needed here. -/
theorem robust_least_iff (hδ : 0 ≤ δ) (ht : 0 < t) (hu : t + δ ≤ 1) :
    IsLeast (robust E B p δ t) b ↔ IsLeast (eligible E B p (t + δ)) b := by
  rw [robust_eq_shift E B p hδ ht hu]

namespace TwoStocks

/-- Two diners each need half a unit of the sole nutrient. In each scenario
exactly one of two perfect substitutes is available. True means cheap. -/
def market : Market Bool Bool Unit Bool where
  yieldMatrix := Matrix.of fun _ _ => 1
  share := fun _ => 1 / 2
  need := fun _ _ => 1 / 2
  price := fun f => if f then 1 else 3
  stock := fun w f => if w = f then 1 else 0

theorem committed_iff (x : Bool → ℝ) (b : ℝ) (w : Bool) :
    market.committed x b w ↔ x w = 1 ∧ x (!w) = 0 ∧ (if w then 1 else 3 : ℝ) ≤ b := by
  cases w <;>
    norm_num [Market.committed, market, commonMenu, sharedMenu, menu, purchaseStock,
      portionContent, Matrix.mulVec, dotProduct, Bool.forall_bool, Prod.forall] <;>
    constructor <;> intro h <;> repeat' first | apply And.intro | linarith

theorem access_iff_price (b : ℝ) (w : Bool) :
    market.access b w ↔ (if w then 1 else 3 : ℝ) ≤ b := by
  rw [Market.access_iff]
  constructor
  · rintro ⟨x, hx⟩
    exact ((committed_iff x b w).mp hx).2.2
  · intro h
    exact ⟨market.stock w, (committed_iff _ _ _).mpr
      ⟨by simp [market], by cases w <;> simp [market], h⟩⟩

/-- Both states admit purchases at three, yet a common precommitted purchase fails. -/
theorem timing_gap :
    (∀ w, market.access 3 w) ∧ ¬ ∃ x, ∀ w, market.committed x 3 w := by
  refine ⟨fun w => (access_iff_price _ _).mpr (by cases w <;> norm_num), ?_⟩
  rintro ⟨x, hx⟩
  have ha : x true = 1 := ((committed_iff _ _ _).mp (hx true)).1
  have hb : x true = 0 := ((committed_iff _ _ _).mp (hx false)).2.1
  linarith

/-- Law indexed by the probability of cheap stock. -/
def law (s : ℝ) (hl : 0 ≤ s) (hu : s ≤ 1) : FinDist Bool :=
  ⟨fun w => if w then s else 1 - s,
    fun w => by cases w <;> simp [hl, sub_nonneg.mpr hu],
    by simp⟩

theorem law_mass (s : ℝ) (hl : 0 ≤ s) (hu : s ≤ 1) (w : Bool) :
    (law s hl hu).pmf w = if w then s else 1 - s := rfl

def nominal : FinDist Bool := law (3 / 4) (by norm_num) (by norm_num)
def adverse : FinDist Bool := law (1 / 2) (by norm_num) (by norm_num)
def favorable : FinDist Bool := law 1 (by norm_num) le_rfl

theorem rate (s : ℝ) (hl : 0 ≤ s) (hu : s ≤ 1) (b : ℝ) :
    chance market.access (law s hl hu) b =
      s * (if 1 ≤ b then 1 else 0) + (1 - s) * (if 3 ≤ b then 1 else 0) := by
  simp only [chance, FinDist.expect, Fintype.sum_bool, law_mass, smul_eq_mul]
  simp [score, access_iff_price]

/-- Both signed probability errors equal the full radius. -/
theorem sharp :
    nominal.tv adverse = 1 / 4 ∧ nominal.tv favorable = 1 / 4 ∧
    chance market.access nominal 1 = 3 / 4 ∧ chance market.access adverse 1 = 1 / 2 ∧
    chance market.access favorable 1 = 1 := by
  simp only [nominal, adverse, favorable, rate, FinDist.tv, Fintype.sum_bool, law_mass]
  norm_num

/-- Two allowed budget levels. -/
def grid : Set ℝ := {1, 3}

theorem low (d : FinDist Bool) {t : ℝ} (h : t ≤ chance market.access d 1) :
    IsLeast (eligible market.access grid d t) 1 := by
  refine ⟨⟨by simp [grid], h⟩, ?_⟩
  rintro x ⟨hx, _⟩
  simp only [grid, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl <;> norm_num

theorem high (d : FinDist Bool) {t : ℝ} (ht : t ≤ 1) (h : chance market.access d 1 < t) :
    IsLeast (eligible market.access grid d t) 3 := by
  have h3 : chance market.access d 3 = 1 := by
    unfold chance
    have hs : score market.access 3 = fun _ => 1 := funext fun w => ite_eq_left (timing_gap.1 w)
    rw [hs, FinDist.expect_const]
  refine ⟨⟨by simp [grid], ht.trans_eq h3.symm⟩, ?_⟩
  rintro x ⟨hx, hx'⟩
  simp only [grid, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · exact (h.not_ge hx').elim
  · exact le_rfl

/-- The two laws hit opposite ends of the same bracket at target 3/4. -/
theorem endpoints :
    IsLeast (eligible market.access grid nominal (3 / 4 - 1 / 4)) 1 ∧
    IsLeast (eligible market.access grid favorable (3 / 4)) 1 ∧
    IsLeast (eligible market.access grid adverse (3 / 4)) 3 ∧
    IsLeast (eligible market.access grid nominal (3 / 4 + 1 / 4)) 3 := by
  obtain ⟨_, _, hn, ha, hf⟩ := sharp
  exact ⟨low _ (by rw [hn]; norm_num), low _ (by rw [hf]; norm_num),
    high _ (by norm_num) (by rw [ha]; norm_num), high _ (by norm_num) (by rw [hn]; norm_num)⟩

/-- Robust optimum is three. The high shifted budget works uniformly, while
the adverse law rules out any cheaper robust amount on the grid. -/
theorem robust_three : IsLeast (robust market.access grid nominal (1 / 4) (3 / 4)) 3 :=
  ⟨shifted_subset _ _ _ endpoints.2.2.2.1,
    fun _ hx => endpoints.2.2.1.2 ⟨hx.1, hx.2 adverse sharp.1.le⟩⟩

/-- Even a shifted confidence of one is unattainable with the one-unit cap. -/
theorem cap_failure :
    (eligible market.access {1} nominal (3 / 4)).Nonempty ∧
    ¬ (eligible market.access {1} nominal (3 / 4 + 1 / 4)).Nonempty := by
  refine ⟨⟨1, rfl, sharp.2.2.1.ge⟩, ?_⟩
  rintro ⟨x, hx, ht⟩
  have he : x = 1 := hx
  rw [he, sharp.2.2.1] at ht
  norm_num at ht

/-- Clipping the high shift at one is unsound. The cheap basket succeeds
nominally with certainty but can fail inside the TV ball. Three still suffices. -/
theorem clipping_fails :
    ¬ (eligible market.access grid favorable (1 + 1 / 4)).Nonempty ∧
    1 ∈ eligible market.access grid favorable 1 ∧
    1 ∉ robust market.access grid favorable (1 / 4) 1 ∧
    3 ∈ robust market.access grid favorable (1 / 4) 1 := by
  refine ⟨above_one _ _ _ (by norm_num), ⟨by simp [grid], sharp.2.2.2.2.ge⟩, ?_,
    ⟨by simp [grid], ?_⟩⟩
  · intro h
    have he := h.2 nominal (by rw [FinDist.tv_comm, sharp.2.1])
    rw [sharp.2.2.1] at he
    norm_num at he
  · intro d _
    have hs : score market.access 3 = fun _ => 1 := funext fun w => ite_eq_left (timing_gap.1 w)
    rw [chance, hs, FinDist.expect_const]


/-- The same confidence requirement is impossible with a preselected basket,
even without a spending cap. The adverse law gives each stock equal weight. -/
theorem no_committed_budget (x : Bool → ℝ) (b : ℝ) :
    b ∉ robust (market.committed x) Set.univ nominal (1 / 4) (3 / 4) := by
  intro h
  have ha := h.2 adverse sharp.1.le
  have hboth : ¬ (market.committed x b true ∧ market.committed x b false) := by
    rintro ⟨ht, hf⟩
    have h1 : x true = 1 := ((committed_iff _ _ _).mp ht).1
    have h0 : x true = 0 := ((committed_iff _ _ _).mp hf).2.1
    linarith
  simp only [chance, adverse, FinDist.expect, Fintype.sum_bool, law_mass, smul_eq_mul] at ha
  by_cases ht : market.committed x b true
  · have hf : ¬ market.committed x b false := fun hf => hboth ⟨ht, hf⟩
    norm_num [score, ht, hf] at ha
  · by_cases hf : market.committed x b false <;> norm_num [score, ht, hf] at ha

end TwoStocks

end MathEconLib.Examples.StockChance
