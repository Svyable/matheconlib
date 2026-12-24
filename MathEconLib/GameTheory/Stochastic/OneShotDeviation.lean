/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.GameTheory.Stochastic.Payoffs

/-!
# One-shot deviation principle for history-dependent unilateral deviations

For the state-dependent stochastic games of `Stochastic/Payoffs.lean` (the #991 design), this
file proves the one-shot deviation principle against arbitrary history-dependent behavioral
unilateral deviations, with the exact approximation certificate.

Fix a discount factor `0 ≤ β < 1`, a behavioral profile `σ` and a player `i`. Player `i`'s
discounted value from a history `h` at a state `s` is `∑' t, β ^ t * stage t h s σ i`
(`Game.value`). A *one-shot deviation* at `(h, s)` replaces player `i`'s mixed action
`σ i h s` by an arbitrary admissible mixed action `d : FinDist (A s i)` for one stage and then
returns to `σ`; its value is `Game.oneShot`.

* `Game.deviationGainBound_of_oneShot` (approximation certificate): if no one-shot deviation at
  any history gains more than `ε`, then no unilateral deviation `Function.update σ i ρ`, with
  `ρ` an arbitrary history-dependent behavioral strategy, gains more than `ε / (1 - β)` from
  any history.
* `Game.oneShot_le_of_deviation` (converse, pointwise): if no unilateral deviation gains more
  than `ε` from `(h, s)`, then no one-shot deviation at `(h, s)` does.
* `Game.deviationGainBound_zero_iff`: the exact principle at `ε = 0`.
* `bonusGame_sharp` (load-bearing falsifier, in `Falsifier` below): a one-state, one-player game
  in which every one-shot gain is at most `ε` and a stationary deviation gains exactly
  `ε / (1 - β)`, so the factor `1 / (1 - β)` cannot be lowered.

The proof is the classical argument behind Blackwell's one-shot deviation principle: the
Bellman recursion of the value at every history (`Game.value_eq`) turns the one-shot bound into
`D ≤ ε + β D` for the deviation gain `D`, and continuity at infinity (bounded stage payoffs and
`β < 1`) closes the iteration. No truncated deviation profile is built.

The stationary specialization (`Game.oneShot_stationary`,
`Game.deviationGainBound_stationary`) is derived from the general theorem and reduces the test
to one inequality per state, in the normalized discounted form of
`Game.discounted_stationary_divided`.

## Non-claims

No equilibrium-existence statement is made. The theorems certify a given profile.

## Main definitions

* `Stochastic.Game.value`, `Stochastic.Game.oneShot`.
* `Stochastic.Game.OneShotGainBound`, `Stochastic.Game.DeviationGainBound`.

## Main statements

* `Stochastic.Game.value_eq`: the Bellman recursion at every history.
* `Stochastic.Game.deviationGainBound_of_oneShot`: the `ε / (1 - β)` certificate.
* `Stochastic.Game.oneShot_le_of_deviation`, `Stochastic.Game.deviationGainBound_zero_iff`.
* `Stochastic.Game.value_nil_eq_discounted`, `Stochastic.Game.deviationGainBound_stationary`.
* `Stochastic.Falsifier.bonusGame_sharp`, `Stochastic.Falsifier.not_deviationGainBound`.

## Tags

stochastic games, one-shot deviation principle, subgame perfection, discounting, unimprovability
-/

@[expose] public section

open MathEconLib.Probability Filter Topology

namespace MathEconLib.GameTheory.Stochastic

variable {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
  {A : S → I → Type*} [∀ s i, Fintype (A s i)]

/-- Expectation respects pointwise equality of the integrand. -/
private lemma expect_congr' {α : Type*} [Fintype α] (d : FinDist α)
    {f g : α → ℝ} (h : ∀ a, f a = g a) : d.expect f = d.expect g := by
  simp only [FinDist.expect_eq_sum, h]

/-- Scalar multiplication factors out of a finite expectation. -/
private lemma expect_mul' {α : Type*} [Fintype α] (d : FinDist α) (c : ℝ)
    (f : α → ℝ) : d.expect (fun a ↦ c * f a) = c * d.expect f := by
  have h := FinDist.expect_smul d c f
  rwa [show (c • f) = (fun a ↦ c * f a) from
    funext fun a ↦ by rw [Pi.smul_apply, smul_eq_mul], smul_eq_mul] at h

/-- A finite expectation of convergent series converges to the expectation of the sums. -/
private lemma hasSum_expect' {α : Type*} [Fintype α] (d : FinDist α)
    (g : α → ℕ → ℝ) (hg : ∀ a, Summable (g a)) :
    HasSum (fun t ↦ d.expect (fun a ↦ g a t)) (d.expect (fun a ↦ ∑' t, g a t)) := by
  have h := hasSum_sum (s := Finset.univ)
    (f := fun a t ↦ d.pmf a • g a t)
    (a := fun a ↦ d.pmf a • ∑' t, g a t)
    (fun a _ ↦ (hg a).hasSum.const_smul (d.pmf a))
  simpa only [FinDist.expect_eq_sum, Finset.sum_apply] using h

omit [Fintype S] in
/-- Joint law of a unilateral deviation: player `i`'s coordinate is replaced by the deviating
mixed action at that history and state. -/
theorem jointLaw_update (σ : Profile A) (i : I) (ρ : Strategy A i) (h : History A) (s : S) :
    jointLaw A (Function.update σ i ρ) h s =
      FinDist.productD (Function.update (fun j ↦ σ j h s) i (ρ h s)) := by
  unfold jointLaw
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hj, Function.update_of_ne hj]

omit [Fintype I] [Fintype S] in
/-- A unilateral deviation that agrees with `σ` at a history leaves every player's behavior at
that history unchanged. -/
private lemma update_apply_eq {σ : Profile A} {i : I} {ρ : Strategy A i} {h : History A}
    (hρ : ρ h = σ i h) (j : I) : Function.update σ i ρ j h = σ j h := by
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self, hρ]
  · rw [Function.update_of_ne hj]

namespace Game

variable (G : Game A)

/-- Player `i`'s discounted value from history `h` at state `s` under profile `σ`, with
discount factor `β`: `∑' t, β ^ t * stage t h s σ i`. -/
noncomputable def value (β : ℝ) (σ : Profile A) (h : History A) (s : S) (i : I) : ℝ :=
  ∑' t, β ^ t * G.stage t h s σ i

/-- The discounted terms are summable for `0 ≤ β < 1`. -/
theorem summable_value_terms {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (σ : Profile A)
    (h : History A) (s : S) (i : I) :
    Summable (fun t ↦ β ^ t * G.stage t h s σ i) := by
  obtain ⟨B, hB⟩ := G.stage_bound
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hβ0 hβ1).mul_left B)
    fun t ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 t), mul_comm B]
  exact mul_le_mul_of_nonneg_left (hB t h s σ i) (pow_nonneg hβ0 t)

/-- A uniform stage bound `B` bounds every value by `B / (1 - β)`. -/
theorem abs_value_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {B : ℝ}
    (hB : ∀ (t : ℕ) (h : History A) (s : S) (σ : Profile A) (i : I), |G.stage t h s σ i| ≤ B)
    (σ : Profile A) (h : History A) (s : S) (i : I) :
    |G.value β σ h s i| ≤ B / (1 - β) := by
  have hsum := (G.summable_value_terms hβ0 hβ1 σ h s i).hasSum
  have hgeom := (hasSum_geometric_of_lt_one hβ0 hβ1).mul_left B
  rw [div_eq_mul_inv]
  refine abs_le.mpr ⟨?_, ?_⟩
  · refine hasSum_le (fun t ↦ ?_) hgeom.neg hsum
    have hs : -B ≤ G.stage t h s σ i := by
      have := neg_abs_le (G.stage t h s σ i)
      linarith [hB t h s σ i]
    have := mul_le_mul_of_nonneg_left hs (pow_nonneg hβ0 t)
    linarith
  · refine hasSum_le (fun t ↦ ?_) hsum hgeom
    have hs : G.stage t h s σ i ≤ B := le_trans (le_abs_self _) (hB t h s σ i)
    have := mul_le_mul_of_nonneg_left hs (pow_nonneg hβ0 t)
    linarith

/-- The Bellman recursion of the value at every history: today's expected stage payoff plus
`β` times the expected value from the extended history. -/
theorem value_eq {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (σ : Profile A) (h : History A)
    (s : S) (i : I) :
    G.value β σ h s i = (jointLaw A σ h s).expect fun a ↦
      (G.stageGame s).payoff i a +
        β * (G.transition s a).expect fun s' ↦ G.value β σ (⟨s, a⟩ :: h) s' i := by
  have hsum := G.summable_value_terms hβ0 hβ1 σ h s i
  have hinner : ∀ (a : JointAction A s) (s' : S),
      Summable (fun t ↦ β ^ t * G.stage t (⟨s, a⟩ :: h) s' σ i) :=
    fun a s' ↦ G.summable_value_terms hβ0 hβ1 σ _ s' i
  have hmid : ∀ a : JointAction A s, Summable (fun t ↦ (G.transition s a).expect fun s' ↦
      β ^ t * G.stage t (⟨s, a⟩ :: h) s' σ i) :=
    fun a ↦ (hasSum_expect' _ _ (hinner a)).summable
  have hshift : ∀ t, β ^ (t + 1) * G.stage (t + 1) h s σ i =
      β * (jointLaw A σ h s).expect fun a ↦ (G.transition s a).expect fun s' ↦
        β ^ t * G.stage t (⟨s, a⟩ :: h) s' σ i := by
    intro t
    have hin : ∀ a : JointAction A s,
        (G.transition s a).expect (fun s' ↦ β ^ t * G.stage t (⟨s, a⟩ :: h) s' σ i) =
          β ^ t * (G.transition s a).expect (fun s' ↦ G.stage t (⟨s, a⟩ :: h) s' σ i) :=
      fun a ↦ expect_mul' _ _ _
    rw [G.stage_succ, expect_congr' _ hin, expect_mul', pow_succ]
    ring
  have htail : (∑' t, β ^ (t + 1) * G.stage (t + 1) h s σ i) =
      β * (jointLaw A σ h s).expect fun a ↦ (G.transition s a).expect fun s' ↦
        G.value β σ (⟨s, a⟩ :: h) s' i := by
    rw [tsum_congr hshift, tsum_mul_left, (hasSum_expect' _ _ hmid).tsum_eq]
    congr 1
    exact expect_congr' _ fun a ↦ (hasSum_expect' _ _ (hinner a)).tsum_eq
  have hmain : G.value β σ h s i = G.stage 0 h s σ i + β * (jointLaw A σ h s).expect fun a ↦
      (G.transition s a).expect fun s' ↦ G.value β σ (⟨s, a⟩ :: h) s' i := by
    change (∑' t, β ^ t * G.stage t h s σ i) = _
    rw [hsum.tsum_eq_zero_add, pow_zero, one_mul, htail]
  rw [hmain, G.stage_zero, ← expect_mul', ← FinDist.expect_add]
  rfl

/-- Value of a one-shot deviation at `(h, s)`: player `i` plays the admissible mixed action
`d` for one stage, everyone else follows `σ`, and `σ` is followed from the next history on. -/
noncomputable def oneShot (β : ℝ) (σ : Profile A) (i : I) (h : History A) (s : S)
    (d : FinDist (A s i)) : ℝ :=
  (FinDist.productD (Function.update (fun j ↦ σ j h s) i d)).expect fun a ↦
    (G.stageGame s).payoff i a +
      β * (G.transition s a).expect fun s' ↦ G.value β σ (⟨s, a⟩ :: h) s' i

/-- The trivial one-shot deviation (play `σ i h s`) recovers the value. -/
theorem oneShot_self {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (σ : Profile A) (i : I)
    (h : History A) (s : S) : G.oneShot β σ i h s (σ i h s) = G.value β σ h s i := by
  rw [G.value_eq hβ0 hβ1, oneShot]
  have : Function.update (fun j ↦ σ j h s) i (σ i h s) = fun j ↦ σ j h s :=
    Function.update_eq_self i _
  rw [this]
  rfl

/-- Every one-shot deviation at every history gains at most `ε` for player `i`. -/
def OneShotGainBound (β : ℝ) (σ : Profile A) (i : I) (ε : ℝ) : Prop :=
  ∀ (h : History A) (s : S) (d : FinDist (A s i)), G.oneShot β σ i h s d ≤ G.value β σ h s i + ε

/-- Every unilateral deviation by player `i`, to an arbitrary history-dependent behavioral
strategy, gains at most `ε` from every history and state. -/
def DeviationGainBound (β : ℝ) (σ : Profile A) (i : I) (ε : ℝ) : Prop :=
  ∀ (ρ : Strategy A i) (h : History A) (s : S),
    G.value β (Function.update σ i ρ) h s i ≤ G.value β σ h s i + ε

/-- **Approximation certificate.** If no one-shot deviation at any history gains more than
`ε`, then no history-dependent unilateral deviation gains more than `ε / (1 - β)`. This is the
classical argument behind Blackwell's one-shot deviation principle, with continuity at infinity
supplied by bounded stage payoffs and `β < 1`. -/
theorem deviationGainBound_of_oneShot {β ε : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {σ : Profile A}
    {i : I} (hos : G.OneShotGainBound β σ i ε) :
    G.DeviationGainBound β σ i (ε / (1 - β)) := by
  intro ρ h₀ s₀
  obtain ⟨B, hB⟩ := G.stage_bound
  have hne : (1 : ℝ) - β ≠ 0 := by linarith
  set τ := Function.update σ i ρ with hτ
  set C := B / (1 - β) + B / (1 - β) with hC
  have hD0 : ∀ h s, G.value β τ h s i - G.value β σ h s i ≤ C := by
    intro h s
    have h1 := (abs_le.mp (G.abs_value_le hβ0 hβ1 hB τ h s i)).2
    have h2 := (abs_le.mp (G.abs_value_le hβ0 hβ1 hB σ h s i)).1
    linarith
  have hstep : ∀ M : ℝ, (∀ h s, G.value β τ h s i - G.value β σ h s i ≤ M) →
      ∀ h s, G.value β τ h s i - G.value β σ h s i ≤ ε + β * M := by
    intro M hM h s
    have hτeq := G.value_eq hβ0 hβ1 τ h s i
    rw [hτ, jointLaw_update, ← hτ] at hτeq
    have hle : G.value β τ h s i ≤ β * M + G.oneShot β σ i h s (ρ h s) := by
      rw [hτeq, oneShot, ← FinDist.expect_const_add]
      refine FinDist.expect_mono _ _ _ fun a ↦ ?_
      have hE : (G.transition s a).expect (fun s' ↦ G.value β τ (⟨s, a⟩ :: h) s' i) ≤
          M + (G.transition s a).expect (fun s' ↦ G.value β σ (⟨s, a⟩ :: h) s' i) := by
        rw [← FinDist.expect_const_add]
        refine FinDist.expect_mono _ _ _ fun s' ↦ ?_
        have := hM (⟨s, a⟩ :: h) s'
        linarith
      have := mul_le_mul_of_nonneg_left hE hβ0
      linarith
    have := hos h s (ρ h s)
    linarith
  have hiter : ∀ n : ℕ, ∀ h s, G.value β τ h s i - G.value β σ h s i ≤
      ε * (1 - β ^ n) / (1 - β) + β ^ n * C := by
    intro n
    induction n with
    | zero =>
        intro h s
        simp only [pow_zero, sub_self, mul_zero, zero_div, one_mul, zero_add]
        exact hD0 h s
    | succ n ih =>
        intro h s
        calc G.value β τ h s i - G.value β σ h s i
            ≤ ε + β * (ε * (1 - β ^ n) / (1 - β) + β ^ n * C) := hstep _ ih h s
          _ = ε * (1 - β ^ (n + 1)) / (1 - β) + β ^ (n + 1) * C := by
            field_simp
            ring
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1
  have hlim : Tendsto (fun n : ℕ ↦ ε * (1 - β ^ n) / (1 - β) + β ^ n * C) atTop
      (𝓝 (ε * (1 - 0) / (1 - β) + 0 * C)) :=
    (((tendsto_const_nhds.sub hp).const_mul ε).div_const (1 - β)).add (hp.mul_const C)
  have := ge_of_tendsto' hlim fun n ↦ hiter n h₀ s₀
  simp only [sub_zero, mul_one, zero_mul, add_zero] at this
  linarith

/-- Stage payoffs from a history depend on the profile only at histories at least as long. -/
theorem stage_congr_of_eq_on_long {σ τ : Profile A} {m : ℕ}
    (hστ : ∀ (j : I) (h : History A), m ≤ h.length → τ j h = σ j h) :
    ∀ (t : ℕ) (h : History A) (s : S) (i : I), m ≤ h.length →
      G.stage t h s τ i = G.stage t h s σ i := by
  have hJ : ∀ (h : History A) (s : S), m ≤ h.length → jointLaw A τ h s = jointLaw A σ h s := by
    intro h s hm
    unfold jointLaw
    rw [show (fun j ↦ τ j h s) = (fun j ↦ σ j h s) from funext fun j ↦ by rw [hστ j h hm]]
  intro t
  induction t with
  | zero =>
      intro h s i hm
      rw [G.stage_zero, G.stage_zero, hJ h s hm]
  | succ t ih =>
      intro h s i hm
      rw [G.stage_succ, G.stage_succ, hJ h s hm]
      refine expect_congr' _ fun a ↦ expect_congr' _ fun s' ↦ ?_
      exact ih _ s' i (by simp only [List.length_cons]; omega)

/-- Values from a history depend on the profile only at histories at least as long. -/
theorem value_congr_of_eq_on_long {β : ℝ} {σ τ : Profile A} {m : ℕ}
    (hστ : ∀ (j : I) (h : History A), m ≤ h.length → τ j h = σ j h)
    (h : History A) (s : S) (i : I) (hm : m ≤ h.length) :
    G.value β τ h s i = G.value β σ h s i :=
  tsum_congr fun t ↦ by rw [G.stage_congr_of_eq_on_long hστ t h s i hm]

/-- **Converse, pointwise.** If no unilateral deviation by player `i` gains more than `ε` from
`(h₀, s₀)`, then no one-shot deviation at `(h₀, s₀)` does: the one-shot deviation is itself a
history-dependent deviation that agrees with `σ` at every later history. -/
theorem oneShot_le_of_deviation {β ε : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {σ : Profile A}
    {i : I} {h₀ : History A} {s₀ : S}
    (hdev : ∀ ρ : Strategy A i,
      G.value β (Function.update σ i ρ) h₀ s₀ i ≤ G.value β σ h₀ s₀ i + ε)
    (d : FinDist (A s₀ i)) : G.oneShot β σ i h₀ s₀ d ≤ G.value β σ h₀ s₀ i + ε := by
  classical
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Strategy A i,
      ρ = fun h ↦ if h = h₀ then Function.update (σ i h₀) s₀ d else σ i h := ⟨_, rfl⟩
  have hρ0 : ρ h₀ s₀ = d := by
    simp [hρ]
  have hlong : ∀ (j : I) (h : History A), h₀.length + 1 ≤ h.length →
      Function.update σ i ρ j h = σ j h := by
    intro j h hl
    have hneq : h ≠ h₀ := by
      rintro rfl
      omega
    refine update_apply_eq ?_ j
    simp [hρ, hneq]
  have heq : G.value β (Function.update σ i ρ) h₀ s₀ i = G.oneShot β σ i h₀ s₀ d := by
    rw [G.value_eq hβ0 hβ1, jointLaw_update, hρ0, oneShot]
    refine expect_congr' _ fun a ↦ ?_
    have hc : ∀ s', G.value β (Function.update σ i ρ) (⟨s₀, a⟩ :: h₀) s' i =
        G.value β σ (⟨s₀, a⟩ :: h₀) s' i :=
      fun s' ↦ G.value_congr_of_eq_on_long hlong _ s' i (by simp)
    rw [expect_congr' _ hc]
  rw [← heq]
  exact hdev ρ

/-- The converse, globally: a deviation bound `ε` at every history implies the one-shot bound
`ε` at every history. -/
theorem oneShotGainBound_of_deviation {β ε : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {σ : Profile A}
    {i : I} (hdev : G.DeviationGainBound β σ i ε) : G.OneShotGainBound β σ i ε :=
  fun h s d ↦ G.oneShot_le_of_deviation hβ0 hβ1 (fun ρ ↦ hdev ρ h s) d

/-- **One-shot deviation principle (exact form).** Player `i` cannot gain from any
history-dependent unilateral deviation at any history if and only if no one-shot deviation at
any history gains. -/
theorem deviationGainBound_zero_iff {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {σ : Profile A}
    {i : I} : G.DeviationGainBound β σ i 0 ↔ G.OneShotGainBound β σ i 0 := by
  refine ⟨G.oneShotGainBound_of_deviation hβ0 hβ1, fun hos ↦ ?_⟩
  have := G.deviationGainBound_of_oneShot hβ0 hβ1 hos
  rwa [zero_div] at this

/-! ### Stationary specialization -/

/-- A stationary profile's stage payoffs do not depend on the history. -/
theorem stage_stationary_history (x : ∀ s, StrategicGame.FiniteMixedStrategy (A s)) :
    ∀ (t : ℕ) (h h' : History A) (s : S) (i : I),
      G.stage t h s (stationary A x) i = G.stage t h' s (stationary A x) i := by
  intro t
  induction t with
  | zero => intro h h' s i; rfl
  | succ t ih =>
      intro h h' s i
      rw [G.stage_succ, G.stage_succ]
      exact expect_congr' _ fun a ↦ expect_congr' _ fun s' ↦ ih _ _ s' i

/-- A stationary profile's value does not depend on the history. -/
theorem value_stationary_history {β : ℝ} (x : ∀ s, StrategicGame.FiniteMixedStrategy (A s))
    (h : History A) (s : S) (i : I) :
    G.value β (stationary A x) h s i = G.value β (stationary A x) [] s i :=
  tsum_congr fun t ↦ by rw [G.stage_stationary_history x t h [] s i]

/-- Regression link to #991/#202: the value from the empty history is the normalized
discounted evaluation of the payoff stream, with first-stage weight `1 - β`. -/
theorem value_nil_eq_discounted {β : ℝ} (hβ1 : β < 1) (σ : Profile A) (s : S) (i : I) :
    G.value β σ [] s i = discounted (G.stream s σ i) (1 - β) / (1 - β) := by
  have hne : (1 : ℝ) - β ≠ 0 := by linarith
  rw [discounted, sub_sub_cancel]
  simp_rw [mul_assoc]
  rw [tsum_mul_left, mul_div_cancel_left₀ _ hne]
  rfl

/-- The one-shot value of a stationary profile, in the normalized discounted form of
`discounted_stationary_divided`: it depends on the state and the deviating mixed action only. -/
theorem oneShot_stationary {β : ℝ} (hβ1 : β < 1)
    (x : ∀ s, StrategicGame.FiniteMixedStrategy (A s)) (i : I) (h : History A) (s : S)
    (d : FinDist (A s i)) :
    G.oneShot β (stationary A x) i h s d =
      (FinDist.productD (Function.update (x s) i d)).expect fun a ↦
        (G.stageGame s).payoff i a + β * (G.transition s a).expect fun s' ↦
          discounted (G.stream s' (stationary A x) i) (1 - β) / (1 - β) := by
  have hV : ∀ (a : JointAction A s) (s' : S), G.value β (stationary A x) (⟨s, a⟩ :: h) s' i =
      discounted (G.stream s' (stationary A x) i) (1 - β) / (1 - β) := fun a s' ↦ by
    rw [G.value_stationary_history, G.value_nil_eq_discounted hβ1]
  unfold oneShot
  simp only [hV]
  rfl

/-- **Stationary specialization of the certificate.** For a stationary profile, one inequality
per state and admissible mixed action certifies that no history-dependent unilateral deviation
gains more than `ε / (1 - β)`. The proof goes through the general theorem. -/
theorem deviationGainBound_stationary {β ε : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (x : ∀ s, StrategicGame.FiniteMixedStrategy (A s)) (i : I)
    (hstate : ∀ (s : S) (d : FinDist (A s i)),
      (FinDist.productD (Function.update (x s) i d)).expect (fun a ↦
        (G.stageGame s).payoff i a + β * (G.transition s a).expect fun s' ↦
          discounted (G.stream s' (stationary A x) i) (1 - β) / (1 - β)) ≤
        discounted (G.stream s (stationary A x) i) (1 - β) / (1 - β) + ε) :
    G.DeviationGainBound β (stationary A x) i (ε / (1 - β)) := by
  refine G.deviationGainBound_of_oneShot hβ0 hβ1 fun h s d ↦ ?_
  rw [G.oneShot_stationary hβ1, G.value_stationary_history, G.value_nil_eq_discounted hβ1]
  exact hstate s d

end Game

/-! ### Falsifier: the factor `1 / (1 - β)` is attained -/

namespace Falsifier

/-- Action sets of the bonus game: one state, one player, actions `Bool`. -/
abbrev BonusAct : Unit → Unit → Type := fun _ _ ↦ Bool

/-- One state, one player: action `true` pays `ε`, action `false` pays `0`. -/
noncomputable def bonusGame (ε : ℝ) : Game BonusAct where
  transition _ _ := FinDist.pure ()
  stageGame _ := ⟨fun _ a ↦ if a () then ε else 0⟩

/-- The profile that always plays `b`. -/
noncomputable def always (b : Bool) : Profile BonusAct := fun _ _ _ ↦ FinDist.pure b

/-- Under `always b` every stage pays `if b then ε else 0`. -/
theorem stage_always (ε : ℝ) (b : Bool) :
    ∀ (t : ℕ) (h : History BonusAct) (s : Unit),
      (bonusGame ε).stage t h s (always b) () = if b then ε else 0 := by
  intro t
  induction t with
  | zero =>
      intro h s
      rw [Game.stage_zero]
      exact StochasticGame.productD_pure_expect (a := fun _ ↦ b) _
  | succ t ih =>
      intro h s
      rw [Game.stage_succ]
      have hin : ∀ a : JointAction BonusAct s,
          ((bonusGame ε).transition s a).expect (fun s' ↦
            (bonusGame ε).stage t (⟨s, a⟩ :: h) s' (always b) ()) = if b then ε else 0 := by
        intro a
        change (FinDist.pure ()).expect _ = _
        rw [FinDist.expect_pure, ih]
      rw [expect_congr' _ hin, FinDist.expect_const]

/-- Under `always b` the value is `(if b then ε else 0) / (1 - β)`. -/
theorem value_always {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (ε : ℝ) (b : Bool)
    (h : History BonusAct) (s : Unit) :
    (bonusGame ε).value β (always b) h s () = (if b then ε else 0) / (1 - β) := by
  unfold Game.value
  simp only [stage_always]
  rw [tsum_mul_right, tsum_geometric_of_lt_one hβ0 hβ1, div_eq_inv_mul]

/-- Deviating from `always false` to `always true` gives `always true`. -/
theorem update_always : Function.update (always false) () (always true ()) = always true := by
  funext j
  cases j
  exact Function.update_self _ _ _

/-- **Sharpness of the certificate.** In the bonus game, every one-shot deviation from
`always false` gains at most `ε`, and the history-dependent (here stationary) deviation to
`always true` gains exactly `ε / (1 - β)`. -/
theorem bonusGame_sharp {β ε : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hε : 0 ≤ ε) :
    (bonusGame ε).OneShotGainBound β (always false) () ε ∧
      (bonusGame ε).value β (Function.update (always false) () (always true ())) [] () () =
        (bonusGame ε).value β (always false) [] () () + ε / (1 - β) := by
  refine ⟨fun h s d ↦ ?_, ?_⟩
  · rw [value_always hβ0 hβ1, Game.oneShot]
    simp only [Bool.false_eq_true, ↓reduceIte, zero_div, zero_add]
    refine le_trans (FinDist.expect_mono _ _ (fun _ ↦ ε) fun a ↦ ?_)
      (FinDist.expect_const _ ε).le
    have hin : ((bonusGame ε).transition s a).expect (fun s' ↦
        (bonusGame ε).value β (always false) (⟨s, a⟩ :: h) s' ()) = 0 := by
      change (FinDist.pure ()).expect _ = _
      rw [FinDist.expect_pure, value_always hβ0 hβ1]
      simp
    rw [hin, mul_zero, add_zero]
    change (if a () then ε else 0) ≤ ε
    split_ifs <;> linarith
  · rw [update_always, value_always hβ0 hβ1, value_always hβ0 hβ1]
    simp

/-- No certificate constant below `ε / (1 - β)` works: the deviation bound fails for every
`c < ε / (1 - β)`. -/
theorem not_deviationGainBound {β ε c : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hε : 0 ≤ ε)
    (hc : c < ε / (1 - β)) : ¬ (bonusGame ε).DeviationGainBound β (always false) () c := by
  intro hdev
  have h1 := hdev (always true ()) [] ()
  rw [(bonusGame_sharp hβ0 hβ1 hε).2] at h1
  linarith

end Falsifier

end MathEconLib.GameTheory.Stochastic
