/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.Poisson

/-!
# Zero long-run variance of a finite Markov reward

Let `v` solve the Poisson equation `r i + ((P i).expect v - v i) = g` for a reward `r` on the
states of a finite chain. In Gordin's martingale approximation the long-run variance of the
reward is the stationary average of the one-step variance of the potential,
`σ² = ∑ᵢ μᵢ ∑ⱼ Pᵢⱼ (v j - (P v) i) ^ 2`.

This file characterizes `σ² = 0` for any stationary law `μ`:

1. it holds exactly when the centred reward is the coboundary of the potential on every
   transition that leaves the support of `μ`, `r i - g = v i - v j`;
2. it holds exactly when the centred reward has zero circulation on every closed walk of
   positive-probability transitions through the support of `μ`, i.e. every such cycle has
   average reward `g`.

No irreducibility or aperiodicity is assumed. A stationary law charges only states that every
one of their successors can reach again, and on those states zero circulation yields a potential
on each communicating class. The new potential differs from `v` by a function that is harmonic
on the support of `μ`, and the variance of such a gradient vanishes by stationarity.

Cycles that avoid the support of `μ` do not matter: a transient self-loop may carry any reward.
A single matching stationary mean does not give zero variance either: a fair coin chain has a
Poisson potential and positive long-run variance.

## Main statements

* `FinDist.longRunVariance_eq_zero_iff_coboundary`: variance zero as a coboundary condition.
* `FinDist.longRunVariance_eq_zero_iff_zeroCirculation`: variance zero as a cycle condition.
* `FinDist.longRunVariance_eq_sum`: the variance in the matrix form of the one-step covariance
  `∑ⱼ Pᵢⱼ (hⱼ - (P h)ᵢ)(hⱼ - (P h)ᵢ)` used for the Markov-chain central limit theorem.

## References

The Poisson equation and Gordin's martingale approximation for the central limit theorem;
the cycle (Kolmogorov-type) characterization of coboundaries on a directed graph.
-/

namespace MathEconLib.Probability.FinDist

variable {α : Type*} [Fintype α]

@[expose] public section

/-- The variance of a potential `v` one step after leaving state `i`. -/
noncomputable def stepVariance (P : α → FinDist α) (v : α → ℝ) (i : α) : ℝ :=
  (P i).expect fun j ↦ (v j - (P i).expect v) ^ 2

/-- The long-run variance of a reward whose Poisson potential is `v`, under the stationary law
`μ`: the `μ`-average of the one-step variance of the potential, as in Gordin's martingale
approximation. -/
noncomputable def longRunVariance (μ : FinDist α) (P : α → FinDist α) (v : α → ℝ) : ℝ :=
  μ.expect (stepVariance P v)

/-- `SupportWalk P c i k s`: there is a walk from `i` to `k` along transitions of positive
probability, and `s` is the sum of `c` over the states that the walk leaves (`k` excluded). -/
inductive SupportWalk (P : α → FinDist α) (c : α → ℝ) (i : α) : α → ℝ → Prop
  /-- The walk that stays at `i`. -/
  | refl : SupportWalk P c i i 0
  /-- Extend a walk ending at `j` by a transition `j → k` of positive probability. -/
  | tail {j k : α} {s : ℝ} :
      SupportWalk P c i j s → 0 < (P j).pmf k → SupportWalk P c i k (s + c j)

/-- Zero circulation of `c` through the support of `μ`: every closed walk of positive-probability
transitions starting from a state charged by `μ` has total `c` equal to zero. -/
def ZeroCirculation (μ : FinDist α) (P : α → FinDist α) (c : α → ℝ) : Prop :=
  ∀ i, 0 < μ.pmf i → ∀ s, SupportWalk P c i i s → s = 0

end

/-- Reachability along transitions of positive probability. -/
private abbrev Reach (P : α → FinDist α) : α → α → Prop :=
  Relation.ReflTransGen fun a b ↦ 0 < (P a).pmf b

private theorem expect_congr_pos (d : FinDist α) {f g : α → ℝ}
    (h : ∀ a, 0 < d.pmf a → f a = g a) : d.expect f = d.expect g := by
  simp only [expect_eq_sum, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rcases (d.nonneg a).eq_or_lt with h0 | hp
  · rw [← h0, zero_mul, zero_mul]
  · rw [h a hp]

private theorem eq_of_expect_eq_of_le (d : FinDist α) {f g : α → ℝ} (hle : ∀ a, f a ≤ g a)
    (he : d.expect f = d.expect g) {a : α} (ha : 0 < d.pmf a) : f a = g a := by
  simp only [expect_eq_sum, smul_eq_mul] at he
  have hall := (Finset.sum_eq_sum_iff_of_le fun b _ ↦
    mul_le_mul_of_nonneg_left (hle b) (d.nonneg b)).mp he a (Finset.mem_univ a)
  exact mul_left_cancel₀ ha.ne' hall

private theorem eq_zero_iff_of_expect (d : FinDist α) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    d.expect f = 0 ↔ ∀ a, 0 < d.pmf a → f a = 0 := by
  simp only [expect_eq_sum, smul_eq_mul]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ mul_nonneg (d.nonneg a) (hf a)]
  refine ⟨fun h a ha ↦ ?_, fun h a _ ↦ ?_⟩
  · exact (mul_eq_zero.mp (h a (Finset.mem_univ a))).resolve_left ha.ne'
  · rcases (d.nonneg a).eq_or_lt with h0 | hp
    · rw [← h0, zero_mul]
    · rw [h a hp, mul_zero]

private theorem pmf_pos_of_stationary {μ : FinDist α} {P : α → FinDist α}
    (hμ : finMixture μ P = μ) {j k : α} (hj : 0 < μ.pmf j) (hk : 0 < (P j).pmf k) :
    0 < μ.pmf k := by
  have he : (finMixture μ P).pmf k = ∑ i, μ.pmf i * (P i).pmf k := finMixture_pmf μ P k
  rw [hμ] at he
  rw [he]
  exact lt_of_lt_of_le (mul_pos hj hk) (Finset.single_le_sum
    (f := fun i ↦ μ.pmf i * (P i).pmf k)
    (fun i _ ↦ mul_nonneg (μ.nonneg i) ((P i).nonneg k)) (Finset.mem_univ j))

/-- Every successor of a state charged by a stationary law can reach that state again: the set
reachable from the successor is closed, and stationarity leaves no mass to flow into it. -/
private theorem reach_back {μ : FinDist α} {P : α → FinDist α} (hμ : finMixture μ P = μ)
    {i j : α} (hi : 0 < μ.pmf i) (hij : 0 < (P i).pmf j) : Reach P j i := by
  classical
  let f : α → ℝ := fun k ↦ if Reach P j k then 1 else 0
  have hf1 (k : α) (hk : Reach P j k) : f k = 1 := by simp [f, hk]
  have hf0' (k : α) (hk : ¬Reach P j k) : f k = 0 := by simp [f, hk]
  have hf0 (k : α) : 0 ≤ f k := by
    by_cases hk : Reach P j k
    · rw [hf1 k hk]; exact zero_le_one
    · rw [hf0' k hk]
  have hle (k : α) : f k ≤ (P k).expect f := by
    by_cases hk : Reach P j k
    · have h1 : (P k).expect f = (P k).expect fun _ ↦ (1 : ℝ) :=
        expect_congr_pos (P k) fun l hl ↦ hf1 l (Relation.ReflTransGen.tail hk hl)
      rw [h1, expect_const, hf1 k hk]
    · rw [hf0' k hk]
      exact expect_nonneg _ _ hf0
  have heq : μ.expect f = μ.expect fun k ↦ (P k).expect f := by
    rw [← expect_finMixture, hμ]
  have hfi := eq_of_expect_eq_of_le μ hle heq hi
  by_contra hn
  have hfi0 : f i = 0 := hf0' i hn
  have hfj : f j = 1 := hf1 j Relation.ReflTransGen.refl
  have hpj : (P i).pmf j ≤ (P i).expect f := by
    rw [expect_eq_sum]
    calc (P i).pmf j = (P i).pmf j • f j := by rw [hfj, smul_eq_mul, mul_one]
      _ ≤ ∑ l, (P i).pmf l • f l := Finset.single_le_sum (f := fun l ↦ (P i).pmf l • f l)
          (fun l _ ↦ smul_nonneg ((P i).nonneg l) (hf0 l)) (Finset.mem_univ j)
  linarith

private theorem exists_walk_of_reach {P : α → FinDist α} (c : α → ℝ) {i k : α}
    (h : Reach P i k) : ∃ s, SupportWalk P c i k s := by
  induction h with
  | refl => exact ⟨0, SupportWalk.refl⟩
  | tail _ hbc ih =>
    obtain ⟨s, hs⟩ := ih
    exact ⟨_, SupportWalk.tail hs hbc⟩

private theorem walk_trans {P : α → FinDist α} {c : α → ℝ} {i j k : α} {s t : ℝ}
    (h₁ : SupportWalk P c i j s) (h₂ : SupportWalk P c j k t) :
    SupportWalk P c i k (s + t) := by
  induction h₂ with
  | refl => rw [add_zero]; exact h₁
  | tail _ hjk ih => rw [← add_assoc]; exact SupportWalk.tail ih hjk

/-- Along a walk from the support of a stationary law, a coboundary telescopes. -/
private theorem walk_telescope {μ : FinDist α} {P : α → FinDist α} (hμ : finMixture μ P = μ)
    {c v : α → ℝ} (hc : ∀ i j, 0 < μ.pmf i → 0 < (P i).pmf j → c i = v i - v j)
    {i k : α} {s : ℝ} (hw : SupportWalk P c i k s) (hi : 0 < μ.pmf i) :
    0 < μ.pmf k ∧ s = v i - v k := by
  induction hw with
  | refl => exact ⟨hi, (sub_self _).symm⟩
  | tail _ hjk ih =>
    obtain ⟨hj, hs⟩ := ih
    refine ⟨pmf_pos_of_stationary hμ hj hjk, ?_⟩
    rw [hs, hc _ _ hj hjk]
    ring

/-- Zero circulation through the support of a stationary law gives a potential for `c` on every
transition that leaves the support. The potential of a state is the total of `c` along a walk to
a chosen state of its communicating class; zero circulation makes this independent of the walk. -/
private theorem exists_potential {μ : FinDist α} {P : α → FinDist α} (hμ : finMixture μ P = μ)
    {c : α → ℝ} (hz : ZeroCirculation μ P c) :
    ∃ φ : α → ℝ, ∀ i j, 0 < μ.pmf i → 0 < (P i).pmf j → c i = φ i - φ j := by
  classical
  rcases isEmpty_or_nonempty α with hα | hα
  · exact ⟨fun _ ↦ 0, fun i ↦ (hα.false i).elim⟩
  obtain ⟨rep, hrep, hrepeq⟩ : ∃ rep : α → α, (∀ k, Reach P k (rep k) ∧ Reach P (rep k) k) ∧
      ∀ i j, (∀ m, (Reach P i m ∧ Reach P m i) ↔ (Reach P j m ∧ Reach P m j)) →
        rep i = rep j :=
    ⟨fun k ↦ Classical.epsilon fun m ↦ Reach P k m ∧ Reach P m k,
      fun k ↦ Classical.epsilon_spec
        (⟨k, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩ :
          ∃ m, Reach P k m ∧ Reach P m k),
      fun i j h ↦ congrArg Classical.epsilon (funext fun m ↦ propext (h m))⟩
  obtain ⟨W, hW⟩ : ∃ W : α → α → ℝ, ∀ k m s, SupportWalk P c k m s →
      SupportWalk P c k m (W k m) :=
    ⟨fun k m ↦ Classical.epsilon (SupportWalk P c k m),
      fun k m s hs ↦ Classical.epsilon_spec (p := SupportWalk P c k m) ⟨s, hs⟩⟩
  have hwd {k m : α} {s t : ℝ} (hk : 0 < μ.pmf k) (hs : SupportWalk P c k m s)
      (ht : SupportWalk P c k m t) (hback : Reach P m k) : s = t := by
    obtain ⟨u, hu⟩ := exists_walk_of_reach c hback
    have h1 := hz k hk _ (walk_trans hs hu)
    have h2 := hz k hk _ (walk_trans ht hu)
    linarith
  refine ⟨fun k ↦ W k (rep k), fun i j hi hij ↦ ?_⟩
  have hji : Reach P j i := reach_back hμ hi hij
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

/-- If the centred reward is a coboundary on the transitions that leave the support of a
stationary law, the long-run variance of any Poisson potential vanishes. The potential differs
from the coboundary by a function `ψ` that is harmonic on the support, and the one-step variance
of `ψ` is `P(ψ ^ 2) - ψ ^ 2`, whose stationary mean is zero. -/
private theorem longRunVariance_eq_zero_of_potential {μ : FinDist α} {P : α → FinDist α}
    (hμ : finMixture μ P = μ) {r v φ : α → ℝ} {g : ℝ}
    (hv : ∀ i, r i + ((P i).expect v - v i) = g)
    (hφ : ∀ i j, 0 < μ.pmf i → 0 < (P i).pmf j → r i - g = φ i - φ j) :
    longRunVariance μ P v = 0 := by
  let ψ : α → ℝ := fun k ↦ v k - φ k
  have hd (i j : α) (hi : 0 < μ.pmf i) (hij : 0 < (P i).pmf j) :
      v j - (P i).expect v = ψ j - ψ i := by
    have h1 := hv i
    have h2 := hφ i j hi hij
    change v j - (P i).expect v = (v j - φ j) - (v i - φ i)
    linarith
  have hharm (i : α) (hi : 0 < μ.pmf i) : ∑ j, (P i).pmf j * ψ j = ψ i := by
    have h0 : (P i).expect (fun j ↦ v j - (P i).expect v) = 0 := by
      rw [expect_sub, expect_const, sub_self]
    rw [expect_congr_pos (P i) (fun j hj ↦ hd i j hi hj), expect_sub, expect_const,
      expect_eq_sum] at h0
    simp only [smul_eq_mul] at h0
    linarith
  have hstep (i : α) (hi : 0 < μ.pmf i) :
      stepVariance P v i = (P i).expect (fun j ↦ ψ j ^ 2) - ψ i ^ 2 := by
    rw [stepVariance, expect_congr_pos (P i) (f := fun j ↦ (v j - (P i).expect v) ^ 2)
      (g := fun j ↦ (ψ j - ψ i) ^ 2) fun j hj ↦ congrArg (· ^ 2) (hd i j hi hj)]
    simp only [expect_eq_sum, smul_eq_mul]
    have e (j : α) : (P i).pmf j * (ψ j - ψ i) ^ 2 =
        (P i).pmf j * ψ j ^ 2 - 2 * ψ i * ((P i).pmf j * ψ j) + ψ i ^ 2 * (P i).pmf j := by
      ring
    rw [Finset.sum_congr rfl fun j _ ↦ e j, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, (P i).sum_one, hharm i hi]
    ring
  rw [longRunVariance, expect_congr_pos μ hstep]
  exact expect_drift_eq_zero hμ (fun j ↦ ψ j ^ 2)

public section

/-- The one-step variance of a potential is nonnegative. -/
theorem stepVariance_nonneg (P : α → FinDist α) (v : α → ℝ) (i : α) :
    0 ≤ stepVariance P v i :=
  expect_nonneg _ _ fun _ ↦ sq_nonneg _

/-- The long-run variance is nonnegative. -/
theorem longRunVariance_nonneg (μ : FinDist α) (P : α → FinDist α) (v : α → ℝ) :
    0 ≤ longRunVariance μ P v :=
  expect_nonneg _ _ (stepVariance_nonneg P v)

/-- The long-run variance in the matrix form of the one-step covariance used for the
Markov-chain central limit theorem: `∑ᵢ μᵢ ∑ⱼ Pᵢⱼ (vⱼ - (P v)ᵢ)(vⱼ - (P v)ᵢ)`. -/
theorem longRunVariance_eq_sum (μ : FinDist α) (P : α → FinDist α) (v : α → ℝ) :
    longRunVariance μ P v = ∑ i, μ.pmf i * ∑ j, (P i).pmf j *
      ((v j - ∑ k, (P i).pmf k * v k) * (v j - ∑ k, (P i).pmf k * v k)) := by
  simp only [longRunVariance, stepVariance, expect_eq_sum, smul_eq_mul, sq]

/-- Zero long-run variance, as a coboundary condition. For a Poisson potential `v` with gain `g`,
the long-run variance under `μ` vanishes exactly when `r i - g = v i - v j` on every transition
`i → j` of positive probability from a state charged by `μ`. No stationarity is needed here. -/
theorem longRunVariance_eq_zero_iff_coboundary (μ : FinDist α) (P : α → FinDist α)
    {r v : α → ℝ} {g : ℝ} (hv : ∀ i, r i + ((P i).expect v - v i) = g) :
    longRunVariance μ P v = 0 ↔
      ∀ i j, 0 < μ.pmf i → 0 < (P i).pmf j → r i - g = v i - v j := by
  have hstep (i : α) :
      stepVariance P v i = 0 ↔ ∀ j, 0 < (P i).pmf j → r i - g = v i - v j := by
    rw [stepVariance, eq_zero_iff_of_expect (P i) fun _ ↦ sq_nonneg _]
    have hi := hv i
    refine forall_congr' fun j ↦ imp_congr_right fun _ ↦ ?_
    rw [sq_eq_zero_iff, sub_eq_zero]
    constructor <;> intro h <;> linarith
  rw [longRunVariance, eq_zero_iff_of_expect μ (stepVariance_nonneg P v)]
  simp only [hstep]
  exact ⟨fun h i j hi hij ↦ h i hi j hij, fun h i hi j hij ↦ h i j hi hij⟩

/-- Zero long-run variance forces zero circulation of the centred reward on every closed walk
through the support of a stationary law: such a cycle has average reward `g`. -/
theorem zeroCirculation_of_longRunVariance_eq_zero {μ : FinDist α} {P : α → FinDist α}
    (hμ : finMixture μ P = μ) {r v : α → ℝ} {g : ℝ}
    (hv : ∀ i, r i + ((P i).expect v - v i) = g) (h0 : longRunVariance μ P v = 0) :
    ZeroCirculation μ P (fun i ↦ r i - g) := by
  intro i hi s hw
  have hc := (longRunVariance_eq_zero_iff_coboundary μ P hv).mp h0
  rw [(walk_telescope hμ (c := fun i ↦ r i - g) hc hw hi).2, sub_self]

/-- Zero circulation of the centred reward through the support of a stationary law gives zero
long-run variance, for every Poisson potential. No irreducibility is assumed. -/
theorem longRunVariance_eq_zero_of_zeroCirculation {μ : FinDist α} {P : α → FinDist α}
    (hμ : finMixture μ P = μ) {r v : α → ℝ} {g : ℝ}
    (hv : ∀ i, r i + ((P i).expect v - v i) = g)
    (hz : ZeroCirculation μ P (fun i ↦ r i - g)) :
    longRunVariance μ P v = 0 := by
  obtain ⟨φ, hφ⟩ := exists_potential hμ hz
  exact longRunVariance_eq_zero_of_potential hμ hv hφ

/-- Zero long-run variance, as a cycle condition. For a stationary law `μ` and a Poisson
potential `v` with gain `g`, the long-run variance vanishes exactly when every closed walk of
positive-probability transitions through the support of `μ` has average reward `g`. -/
theorem longRunVariance_eq_zero_iff_zeroCirculation {μ : FinDist α} {P : α → FinDist α}
    (hμ : finMixture μ P = μ) {r v : α → ℝ} {g : ℝ}
    (hv : ∀ i, r i + ((P i).expect v - v i) = g) :
    longRunVariance μ P v = 0 ↔ ZeroCirculation μ P (fun i ↦ r i - g) :=
  ⟨zeroCirculation_of_longRunVariance_eq_zero hμ hv,
    longRunVariance_eq_zero_of_zeroCirculation hμ hv⟩

/-- Positive long-run variance from a single cycle: a closed walk through the support of a
stationary law whose average reward differs from `g` makes the variance strictly positive. -/
theorem longRunVariance_pos_of_walk {μ : FinDist α} {P : α → FinDist α}
    (hμ : finMixture μ P = μ) {r v : α → ℝ} {g : ℝ}
    (hv : ∀ i, r i + ((P i).expect v - v i) = g) {i : α} {s : ℝ} (hi : 0 < μ.pmf i)
    (hw : SupportWalk P (fun i ↦ r i - g) i i s) (hs : s ≠ 0) :
    0 < longRunVariance μ P v :=
  (longRunVariance_nonneg μ P v).lt_of_ne fun h ↦
    hs (zeroCirculation_of_longRunVariance_eq_zero hμ hv h.symm i hi s hw)

end

end MathEconLib.Probability.FinDist
