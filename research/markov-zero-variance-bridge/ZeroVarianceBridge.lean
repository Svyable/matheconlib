/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson

The lemmas `measurable_centredSum'`, `memLp_centredSum'` and `tendsto_variance_centredSum_div'`
below reproduce private lemmas of `MarkovChains.AdditiveFunctional.CentralLimit` from
https://github.com/vltanh/lean4-markov-chains at commit
a8cde343249f928b975edb21c0261b37fd58e277 (Apache License 2.0), so that the variance of the
central limit theorem can be named outside that file.
-/
module

public import MarkovChains.AdditiveFunctional.CentralLimit

/-!
# When the Markov-chain central limit theorem has zero variance

The library `MarkovChains` (https://github.com/vltanh/lean4-markov-chains) proves the central
limit theorem for an irreducible finite chain: `centredSum π f X N / √N` converges in distribution
to a normal law of mean zero and some variance `v ≥ 0`, from every initial law. The proof goes
through a solution `h` of the Poisson equation `h - P h = f - π f` and Gordin's martingale, and
the variance is `∑ᵢ πᵢ ∑ⱼ Pᵢⱼ (hⱼ - (P h)ᵢ) ^ 2`. The library leaves open when `v > 0`.

This file answers it. Write `c = f - π f` for the centred reward.

* `MarkovChain.ZeroVariance.sum_stepCovariance_eq_zero_iff_coboundary`: the variance vanishes
  exactly when `c i = h i - h j` on every transition `i → j` of positive probability from a state
  charged by `π`.
* `MarkovChain.ZeroVariance.sum_stepCovariance_eq_zero_iff_zeroCirculation`: the variance
  vanishes exactly when `c` sums to zero around every closed walk of positive-probability
  transitions through the support of `π`.
* `MarkovChain.ZeroVariance.exists_clt_variance_eq_zero_iff`: the library's central limit
  theorem, with its variance named and the zero case characterized by zero circulation.
* `MarkovChain.ZeroVariance.exists_integral_sq_le_of_zeroCirculation`: with zero circulation the
  second moment of the centred sum grows at most like `√N`, from every initial law.

The combinatorial half assumes only a stationary law, not irreducibility. The ingredients are the
Poisson equation, Gordin's martingale approximation, and the cycle characterization of
coboundaries on a directed graph.
-/

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped NNReal

namespace MarkovChain.ZeroVariance

universe u

variable {S : Type*} [Fintype S] [DecidableEq S]

@[expose] public section

/-- `SupportWalk P c i k s`: there is a walk from `i` to `k` along transitions of positive
probability, and `s` is the sum of `c` over the states the walk leaves (`k` excluded). -/
inductive SupportWalk (P : Matrix S S ℝ) (c : S → ℝ) (i : S) : S → ℝ → Prop
  /-- The walk that stays at `i`. -/
  | refl : SupportWalk P c i i 0
  /-- Extend a walk ending at `j` by a transition `j → k` of positive probability. -/
  | tail {j k : S} {s : ℝ} : SupportWalk P c i j s → 0 < P j k → SupportWalk P c i k (s + c j)

/-- Zero circulation of `c` through the support of `π`: every closed walk of positive-probability
transitions starting from a state charged by `π` has total `c` equal to zero. -/
def ZeroCirculation (π : S → ℝ) (P : Matrix S S ℝ) (c : S → ℝ) : Prop :=
  ∀ i, 0 < π i → ∀ s, SupportWalk P c i i s → s = 0

end

variable {P : Matrix S S ℝ} {π : S → ℝ}

/-- Reachability along transitions of positive probability. -/
private abbrev Reach (P : Matrix S S ℝ) : S → S → Prop :=
  Relation.ReflTransGen fun a b ↦ 0 < P a b

omit [DecidableEq S] in
private theorem stat_apply (hπ : IsStationary P π) (j : S) : ∑ i, π i * P i j = π j :=
  congrFun hπ.2.2 j

omit [DecidableEq S] in
private theorem mulVec_apply' (h : S → ℝ) (i : S) : P.mulVec h i = ∑ j, P i j * h j := rfl

omit [DecidableEq S] in
/-- Stationarity: the `π`-mean of `P f` is the `π`-mean of `f`. -/
private theorem sum_mul_sum_eq (hπ : IsStationary P π) (f : S → ℝ) :
    ∑ i, π i * ∑ j, P i j * f j = ∑ j, π j * f j := by
  simp_rw [mul_sum, ← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← sum_mul, stat_apply hπ j]

omit [DecidableEq S] in
private theorem sum_congr_pos {w f g : S → ℝ} (hw : ∀ a, 0 ≤ w a)
    (h : ∀ a, 0 < w a → f a = g a) : ∑ a, w a * f a = ∑ a, w a * g a := by
  refine sum_congr rfl fun a _ ↦ ?_
  rcases (hw a).eq_or_lt with h0 | hp
  · rw [← h0, zero_mul, zero_mul]
  · rw [h a hp]

omit [DecidableEq S] in
private theorem eq_of_sum_eq_of_le {w f g : S → ℝ} (hw : ∀ a, 0 ≤ w a) (hle : ∀ a, f a ≤ g a)
    (he : ∑ a, w a * f a = ∑ a, w a * g a) {a : S} (ha : 0 < w a) : f a = g a := by
  have hall := (sum_eq_sum_iff_of_le fun b _ ↦
    mul_le_mul_of_nonneg_left (hle b) (hw b)).mp he a (mem_univ a)
  exact mul_left_cancel₀ ha.ne' hall

omit [DecidableEq S] in
private theorem sum_mul_eq_zero_iff {w f : S → ℝ} (hw : ∀ a, 0 ≤ w a) (hf : ∀ a, 0 ≤ f a) :
    ∑ a, w a * f a = 0 ↔ ∀ a, 0 < w a → f a = 0 := by
  rw [sum_eq_zero_iff_of_nonneg fun a _ ↦ mul_nonneg (hw a) (hf a)]
  refine ⟨fun h a ha ↦ ?_, fun h a _ ↦ ?_⟩
  · exact (mul_eq_zero.mp (h a (mem_univ a))).resolve_left ha.ne'
  · rcases (hw a).eq_or_lt with h0 | hp
    · rw [← h0, zero_mul]
    · rw [h a hp, mul_zero]

private theorem pos_of_stationary (hP : P ∈ Matrix.rowStochastic ℝ S) (hπ : IsStationary P π)
    {j k : S} (hj : 0 < π j) (hk : 0 < P j k) : 0 < π k := by
  rw [← stat_apply hπ k]
  exact lt_of_lt_of_le (mul_pos hj hk) (single_le_sum (f := fun i ↦ π i * P i k)
    (fun i _ ↦ mul_nonneg (hπ.1 i) (Matrix.nonneg_of_mem_rowStochastic hP)) (mem_univ j))

/-- Every successor of a state charged by a stationary law reaches that state again: the set
reachable from the successor is closed, and stationarity leaves no mass to flow into it. -/
private theorem reach_back (hP : P ∈ Matrix.rowStochastic ℝ S) (hπ : IsStationary P π)
    {i j : S} (hi : 0 < π i) (hij : 0 < P i j) : Reach P j i := by
  classical
  have hPn (a b : S) : 0 ≤ P a b := Matrix.nonneg_of_mem_rowStochastic hP
  let f : S → ℝ := fun k ↦ if Reach P j k then 1 else 0
  have hf1 (k : S) (hk : Reach P j k) : f k = 1 := by simp [f, hk]
  have hf0' (k : S) (hk : ¬Reach P j k) : f k = 0 := by simp [f, hk]
  have hf0 (k : S) : 0 ≤ f k := by
    by_cases hk : Reach P j k
    · rw [hf1 k hk]; exact zero_le_one
    · rw [hf0' k hk]
  have hle (k : S) : f k ≤ ∑ l, P k l * f l := by
    by_cases hk : Reach P j k
    · have h1 : ∑ l, P k l * f l = ∑ l, P k l * 1 :=
        sum_congr_pos (hPn k) fun l hl ↦ hf1 l (Relation.ReflTransGen.tail hk hl)
      simp only [mul_one] at h1
      rw [h1, Matrix.sum_row_of_mem_rowStochastic hP k, hf1 k hk]
    · rw [hf0' k hk]
      exact sum_nonneg fun l _ ↦ mul_nonneg (hPn k l) (hf0 l)
  have heq : ∑ k, π k * f k = ∑ k, π k * ∑ l, P k l * f l := (sum_mul_sum_eq hπ f).symm
  have hfi := eq_of_sum_eq_of_le hπ.1 hle heq hi
  by_contra hn
  have hfi0 : f i = 0 := hf0' i hn
  have hfj : f j = 1 := hf1 j Relation.ReflTransGen.refl
  have hpj : P i j ≤ ∑ l, P i l * f l := by
    calc P i j = P i j * f j := by rw [hfj, mul_one]
      _ ≤ ∑ l, P i l * f l := single_le_sum (f := fun l ↦ P i l * f l)
          (fun l _ ↦ mul_nonneg (hPn i l) (hf0 l)) (mem_univ j)
  linarith

omit [Fintype S] [DecidableEq S] in
private theorem exists_walk_of_reach (c : S → ℝ) {i k : S} (h : Reach P i k) :
    ∃ s, SupportWalk P c i k s := by
  induction h with
  | refl => exact ⟨0, SupportWalk.refl⟩
  | tail _ hbc ih =>
    obtain ⟨s, hs⟩ := ih
    exact ⟨_, SupportWalk.tail hs hbc⟩

omit [Fintype S] [DecidableEq S] in
private theorem walk_trans {c : S → ℝ} {i j k : S} {s t : ℝ}
    (h₁ : SupportWalk P c i j s) (h₂ : SupportWalk P c j k t) :
    SupportWalk P c i k (s + t) := by
  induction h₂ with
  | refl => rw [add_zero]; exact h₁
  | tail _ hjk ih => rw [← add_assoc]; exact SupportWalk.tail ih hjk

/-- Along a walk from the support of a stationary law, a coboundary telescopes. -/
private theorem walk_telescope (hP : P ∈ Matrix.rowStochastic ℝ S) (hπ : IsStationary P π)
    {c v : S → ℝ} (hc : ∀ i j, 0 < π i → 0 < P i j → c i = v i - v j)
    {i k : S} {s : ℝ} (hw : SupportWalk P c i k s) (hi : 0 < π i) :
    0 < π k ∧ s = v i - v k := by
  induction hw with
  | refl => exact ⟨hi, (sub_self _).symm⟩
  | tail _ hjk ih =>
    obtain ⟨hj, hs⟩ := ih
    refine ⟨pos_of_stationary hP hπ hj hjk, ?_⟩
    rw [hs, hc _ _ hj hjk]
    ring

/-- Zero circulation through the support of a stationary law gives a potential for `c` on every
transition that leaves the support: the total of `c` along a walk to a chosen state of the
communicating class, which zero circulation makes independent of the walk. -/
private theorem exists_potential (hP : P ∈ Matrix.rowStochastic ℝ S) (hπ : IsStationary P π)
    {c : S → ℝ} (hz : ZeroCirculation π P c) :
    ∃ φ : S → ℝ, ∀ i j, 0 < π i → 0 < P i j → c i = φ i - φ j := by
  classical
  rcases isEmpty_or_nonempty S with hS | hS
  · exact ⟨fun _ ↦ 0, fun i ↦ (hS.false i).elim⟩
  obtain ⟨rep, hrep, hrepeq⟩ : ∃ rep : S → S, (∀ k, Reach P k (rep k) ∧ Reach P (rep k) k) ∧
      ∀ i j, (∀ m, (Reach P i m ∧ Reach P m i) ↔ (Reach P j m ∧ Reach P m j)) →
        rep i = rep j :=
    ⟨fun k ↦ Classical.epsilon fun m ↦ Reach P k m ∧ Reach P m k,
      fun k ↦ Classical.epsilon_spec
        (⟨k, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩ :
          ∃ m, Reach P k m ∧ Reach P m k),
      fun i j h ↦ congrArg Classical.epsilon (funext fun m ↦ propext (h m))⟩
  obtain ⟨W, hW⟩ : ∃ W : S → S → ℝ, ∀ k m s, SupportWalk P c k m s →
      SupportWalk P c k m (W k m) :=
    ⟨fun k m ↦ Classical.epsilon (SupportWalk P c k m),
      fun k m s hs ↦ Classical.epsilon_spec (p := SupportWalk P c k m) ⟨s, hs⟩⟩
  have hwd {k m : S} {s t : ℝ} (hk : 0 < π k) (hs : SupportWalk P c k m s)
      (ht : SupportWalk P c k m t) (hback : Reach P m k) : s = t := by
    obtain ⟨u, hu⟩ := exists_walk_of_reach c hback
    have h1 := hz k hk _ (walk_trans hs hu)
    have h2 := hz k hk _ (walk_trans ht hu)
    linarith
  refine ⟨fun k ↦ W k (rep k), fun i j hi hij ↦ ?_⟩
  have hji : Reach P j i := reach_back hP hπ hi hij
  have hij' : Reach P i j := Relation.ReflTransGen.single hij
  have hr : rep i = rep j := hrepeq i j fun m ↦
    ⟨fun ⟨h1, h2⟩ ↦ ⟨Relation.ReflTransGen.trans hji h1, Relation.ReflTransGen.trans h2 hij'⟩,
      fun ⟨h1, h2⟩ ↦ ⟨Relation.ReflTransGen.trans hij' h1, Relation.ReflTransGen.trans h2 hji⟩⟩
  obtain ⟨hjm, hmj⟩ := hrep j
  obtain ⟨t, ht⟩ := exists_walk_of_reach c hjm
  have hjW := hW j (rep j) t ht
  have hwalk : SupportWalk P c i (rep j) (0 + c i + W j (rep j)) :=
    walk_trans (SupportWalk.tail SupportWalk.refl hij) hjW
  have e : 0 + c i + W j (rep j) = W i (rep j) :=
    hwd hi hwalk (hW i (rep j) _ hwalk) (Relation.ReflTransGen.trans hmj hji)
  change c i = W i (rep i) - W j (rep j)
  rw [hr]
  linarith

/-- A coboundary on the support makes the variance vanish: the Poisson solution differs from the
potential by a function `ψ` harmonic on the support, whose one-step variance `P(ψ²) - ψ²` has
stationary mean zero. -/
private theorem sum_stepCovariance_eq_zero_of_potential (hP : P ∈ Matrix.rowStochastic ℝ S)
    (hπ : IsStationary P π) {c h φ : S → ℝ} (hh : ∀ i, h i - P.mulVec h i = c i)
    (hφ : ∀ i j, 0 < π i → 0 < P i j → c i = φ i - φ j) :
    ∑ i, π i * stepCovariance P h h i = 0 := by
  have hPn (a b : S) : 0 ≤ P a b := Matrix.nonneg_of_mem_rowStochastic hP
  have hrow (i : S) : ∑ j, P i j = 1 := Matrix.sum_row_of_mem_rowStochastic hP i
  let ψ : S → ℝ := fun k ↦ h k - φ k
  have hd (i j : S) (hi : 0 < π i) (hij : 0 < P i j) : h j - P.mulVec h i = ψ j - ψ i := by
    have h1 := hh i
    have h2 := hφ i j hi hij
    change h j - P.mulVec h i = (h j - φ j) - (h i - φ i)
    linarith
  have hharm (i : S) (hi : 0 < π i) : ∑ j, P i j * ψ j = ψ i := by
    have h0 : ∑ j, P i j * (h j - P.mulVec h i) = 0 := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hrow, one_mul, mulVec_apply', sub_self]
    rw [sum_congr_pos (hPn i) (fun j hj ↦ hd i j hi hj)] at h0
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hrow, one_mul] at h0
    linarith
  have hstep (i : S) (hi : 0 < π i) :
      stepCovariance P h h i = ∑ j, P i j * ψ j ^ 2 - ψ i ^ 2 := by
    rw [stepCovariance, sum_congr_pos (hPn i) (f := fun j ↦ (h j - P.mulVec h i) *
      (h j - P.mulVec h i)) (g := fun j ↦ (ψ j - ψ i) * (ψ j - ψ i))
      fun j hj ↦ by simp only [hd i j hi hj]]
    have e (j : S) : P i j * ((ψ j - ψ i) * (ψ j - ψ i)) =
        P i j * ψ j ^ 2 - 2 * ψ i * (P i j * ψ j) + ψ i ^ 2 * P i j := by
      ring
    rw [sum_congr rfl fun j _ ↦ e j, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
      hrow, hharm i hi]
    ring
  rw [sum_congr_pos hπ.1 hstep]
  simp only [mul_sub, sum_sub_distrib, sum_mul_sum_eq hπ, sub_self]

public section

/-- The variance of the central limit theorem, as a coboundary condition. For a solution `h` of
the Poisson equation `h - P h = c`, the variance `∑ᵢ πᵢ stepCovariance P h h i` vanishes exactly
when `c i = h i - h j` on every transition `i → j` of positive probability from a state charged
by `π`. Neither stationarity nor irreducibility is needed. -/
theorem sum_stepCovariance_eq_zero_iff_coboundary (hP : P ∈ Matrix.rowStochastic ℝ S)
    {π : S → ℝ} (hπ0 : ∀ i, 0 ≤ π i) {c h : S → ℝ} (hh : ∀ i, h i - P.mulVec h i = c i) :
    ∑ i, π i * stepCovariance P h h i = 0 ↔
      ∀ i j, 0 < π i → 0 < P i j → c i = h i - h j := by
  have hPn (a b : S) : 0 ≤ P a b := Matrix.nonneg_of_mem_rowStochastic hP
  have hstep (i : S) :
      stepCovariance P h h i = 0 ↔ ∀ j, 0 < P i j → c i = h i - h j := by
    rw [stepCovariance, sum_mul_eq_zero_iff (hPn i) fun _ ↦ mul_self_nonneg _]
    have hi := hh i
    refine forall_congr' fun j ↦ imp_congr_right fun _ ↦ ?_
    rw [mul_self_eq_zero, sub_eq_zero]
    constructor <;> intro e <;> linarith
  rw [sum_mul_eq_zero_iff hπ0 (stepCovariance_self_nonneg hP h)]
  simp only [hstep]
  exact ⟨fun H i j hi hij ↦ H i hi j hij, fun H i hi j hij ↦ H i j hi hij⟩

/-- The variance of the central limit theorem, as a cycle condition. For a stationary law `π`
and a solution `h` of the Poisson equation `h - P h = c`, the variance
`∑ᵢ πᵢ stepCovariance P h h i` vanishes exactly when `c` sums to zero around every closed walk
of positive-probability transitions through the support of `π`. No irreducibility is assumed. -/
theorem sum_stepCovariance_eq_zero_iff_zeroCirculation (hP : P ∈ Matrix.rowStochastic ℝ S)
    {π : S → ℝ} (hπ : IsStationary P π) {c h : S → ℝ} (hh : ∀ i, h i - P.mulVec h i = c i) :
    ∑ i, π i * stepCovariance P h h i = 0 ↔ ZeroCirculation π P c := by
  refine ⟨fun h0 i hi s hw ↦ ?_, fun hz ↦ ?_⟩
  · have hc := (sum_stepCovariance_eq_zero_iff_coboundary hP hπ.1 hh).mp h0
    rw [(walk_telescope hP hπ hc hw hi).2, sub_self]
  · obtain ⟨φ, hφ⟩ := exists_potential hP hπ hz
    exact sum_stepCovariance_eq_zero_of_potential hP hπ hh hφ

/-- Positive variance from a single cycle: a closed walk through the support of a stationary law
along which the centred reward does not sum to zero makes the variance strictly positive. -/
theorem sum_stepCovariance_pos_of_walk (hP : P ∈ Matrix.rowStochastic ℝ S) {π : S → ℝ}
    (hπ : IsStationary P π) {c h : S → ℝ} (hh : ∀ i, h i - P.mulVec h i = c i) {i : S}
    {s : ℝ} (hi : 0 < π i) (hw : SupportWalk P c i i s) (hs : s ≠ 0) :
    0 < ∑ i, π i * stepCovariance P h h i :=
  (sum_nonneg fun k _ ↦ mul_nonneg (hπ.1 k) (stepCovariance_self_nonneg hP h k)).lt_of_ne
    fun e ↦ hs ((sum_stepCovariance_eq_zero_iff_zeroCirculation hP hπ hh).mp e.symm i hi s hw)

end

variable [MeasurableSpace S] [DiscreteMeasurableSpace S]

omit [DecidableEq S] in
private theorem measurable_centredSum' {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → S}
    (hX : ∀ k, Measurable (X k)) (π f : S → ℝ) (N : ℕ) : Measurable (centredSum π f X N) :=
  Finset.measurable_fun_sum _ fun t _ ↦ (Measurable.of_discrete.comp (hX t)).sub_const _

omit [DecidableEq S] in
private theorem memLp_centredSum' {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    [IsProbabilityMeasure Pr] {X : ℕ → Ω → S} (hX : ∀ k, Measurable (X k)) (π f : S → ℝ)
    (N : ℕ) : MemLp (centredSum π f X N) 2 Pr := by
  refine memLp_finsetSum _ fun t _ ↦ MemLp.of_bound (C := ∑ i, |f i - ∑ s, f s * π s|)
    ((Measurable.of_discrete.comp (hX t)).sub_const _).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  exact single_le_sum (f := fun i ↦ |f i - ∑ s, f s * π s|) (fun _ _ ↦ abs_nonneg _) (mem_univ _)

/-- The variance of the centred sum divided by `N` tends to `∑ i, π i * stepCovariance P h h i`
for any solution `h` of the Poisson equation (reproduced from `MarkovChains`, where it is
private). -/
private theorem tendsto_variance_centredSum_div' (hP : P ∈ Matrix.rowStochastic ℝ S)
    (hirr : P.IsIrreducible) {π : S → ℝ} (hπ : IsStationary P π) {f h : S → ℝ}
    (hh : ∀ i, h i - P.mulVec h i = f i - ∑ s, f s * π s) {Ω : Type u} [MeasurableSpace Ω]
    {Pr : Measure Ω} [IsProbabilityMeasure Pr] {μ : S → ℝ} {X : ℕ → Ω → S}
    (hX : IsMarkovChain Pr μ P X) :
    Tendsto (fun N : ℕ ↦ Var[centredSum π f X N; Pr] / N) atTop
      (𝓝 (∑ i, π i * stepCovariance P h h i)) := by
  set v := ∑ i, π i * stepCovariance P h h i
  obtain ⟨C₁, hC₁⟩ := exists_abs_integral_centredSum_le.{u} hP hirr hπ f
  obtain ⟨C₂, hC₂⟩ := exists_abs_integral_mul_sub_le_of_poissonEquation.{u} hP hirr hπ hh hh
  have hvar (N : ℕ) : Var[centredSum π f X N; Pr] =
      ∫ ω, centredSum π f X N ω * centredSum π f X N ω ∂Pr -
        (∫ ω, centredSum π f X N ω ∂Pr) ^ 2 := by
    rw [variance_eq_sub (memLp_centredSum' hX.1 π f N)]
    simp only [Pi.pow_apply, sq]
  have hbound (N : ℕ) (hN : 0 < N) :
      |Var[centredSum π f X N; Pr] / N - v| ≤ C₂ / √N + C₁ ^ 2 / N := by
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have h1 := hC₁ Ω Pr μ X hX N
    have h2 := hC₂ Ω Pr μ X hX N
    have h3 : Var[centredSum π f X N; Pr] / N - v =
        (∫ ω, centredSum π f X N ω * centredSum π f X N ω ∂Pr - N * v) / N -
          (∫ ω, centredSum π f X N ω ∂Pr) ^ 2 / N := by
      rw [hvar]
      field_simp
      ring
    have h4 : C₂ / √N = C₂ * √N / N := by
      rw [div_eq_div_iff (Real.sqrt_pos.2 hN0).ne' hN0.ne', mul_assoc, Real.mul_self_sqrt hN0.le]
    rw [h3, h4]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_of_pos hN0]
      gcongr
    · rw [abs_div, abs_of_pos hN0, abs_pow]
      gcongr
  have hlim : Tendsto (fun N : ℕ ↦ C₂ / √N + C₁ ^ 2 / N) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop C₂
    have h2 := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (C₁ ^ 2)
    simpa using h1.add h2
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ ↦
    norm_nonneg _) ?_ hlim)
  filter_upwards [eventually_gt_atTop 0] with N hN using hbound N hN

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
private theorem exists_poissonEquation_sub_mean' (hP : P ∈ Matrix.rowStochastic ℝ S)
    (hirr : P.IsIrreducible) {π : S → ℝ} (hπ : IsStationary P π) (f : S → ℝ) :
    ∃ h : S → ℝ, ∀ i, h i - P.mulVec h i = f i - ∑ s, f s * π s :=
  exists_poissonEquation hP hirr hπ (g := fun i ↦ f i - ∑ s, f s * π s) (by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hπ.2.1, one_mul]
    simp only [mul_comm, sub_self])

public section

/-- **The Markov-chain central limit theorem with its degenerate case characterized.** For an
irreducible finite chain with stationary law `π` and a reward `f`, there is `v ≥ 0` such that from
every initial law `centredSum π f X N / √N` converges in distribution to `N(0, v)` and
`Var (centredSum π f X N) / N → v`; and `v = 0` exactly when the centred reward `f - π f` has
zero circulation around every closed walk of positive-probability transitions. -/
theorem exists_clt_variance_eq_zero_iff (hP : P ∈ Matrix.rowStochastic ℝ S)
    (hirr : P.IsIrreducible) {π : S → ℝ} (hπ : IsStationary P π) (f : S → ℝ) :
    ∃ v : ℝ≥0, (∀ (Ω : Type u) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
      (μ : S → ℝ) (X : ℕ → Ω → S), IsMarkovChain Pr μ P X →
        TendstoInDistribution (fun (N : ℕ) ω ↦ centredSum π f X N ω / √N) atTop id (fun _ ↦ Pr)
          (gaussianReal 0 v) ∧
        Tendsto (fun N : ℕ ↦ Var[centredSum π f X N; Pr] / N) atTop (𝓝 v)) ∧
      ((v : ℝ) = 0 ↔ ZeroCirculation π P (fun i ↦ f i - ∑ s, f s * π s)) := by
  obtain ⟨h, hh⟩ := exists_poissonEquation_sub_mean' hP hirr hπ f
  have hv : 0 ≤ ∑ i, π i * stepCovariance P h h i :=
    sum_nonneg fun i _ ↦ mul_nonneg (hπ.1 i) (stepCovariance_self_nonneg hP h i)
  refine ⟨⟨_, hv⟩, fun Ω _ Pr _ μ X hX ↦ ?_,
    sum_stepCovariance_eq_zero_iff_zeroCirculation hP hπ hh⟩
  obtain ⟨w, hw⟩ := exists_tendstoInDistribution_centredSum.{u} hP hirr hπ f
  obtain ⟨hd, ht⟩ := hw Ω Pr μ X hX
  have he : (w : ℝ) = ∑ i, π i * stepCovariance P h h i :=
    tendsto_nhds_unique ht (tendsto_variance_centredSum_div' hP hirr hπ hh hX)
  have hw' : w = ⟨_, hv⟩ := NNReal.eq he
  subst hw'
  exact ⟨hd, ht⟩

/-- **Zero circulation gives a sub-diffusive centred sum.** If the centred reward has zero
circulation through the support of `π`, then from every initial law the second moment of the
centred sum is at most `C √N`. -/
theorem exists_integral_sq_le_of_zeroCirculation (hP : P ∈ Matrix.rowStochastic ℝ S)
    (hirr : P.IsIrreducible) {π : S → ℝ} (hπ : IsStationary P π) {f : S → ℝ}
    (hz : ZeroCirculation π P (fun i ↦ f i - ∑ s, f s * π s)) :
    ∃ C : ℝ, ∀ (Ω : Type u) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
      (μ : S → ℝ) (X : ℕ → Ω → S), IsMarkovChain Pr μ P X → ∀ N : ℕ,
        ∫ ω, centredSum π f X N ω * centredSum π f X N ω ∂Pr ≤ C * √N := by
  obtain ⟨h, hh⟩ := exists_poissonEquation_sub_mean' hP hirr hπ f
  have h0 := (sum_stepCovariance_eq_zero_iff_zeroCirculation hP hπ hh).mpr hz
  obtain ⟨C, hC⟩ := exists_abs_integral_mul_sub_le_of_poissonEquation.{u} hP hirr hπ hh hh
  refine ⟨C, fun Ω _ Pr _ μ X hX N ↦ ?_⟩
  have e := hC Ω Pr μ X hX N
  rw [h0, mul_zero, sub_zero] at e
  exact (le_abs_self _).trans e

end

end MarkovChain.ZeroVariance
