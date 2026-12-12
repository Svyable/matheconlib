/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.GameTheory.Strategic.DiscountedShapley
import Mathlib.Tactic

/-!
# Discounted certificates on finite history laws

A stationary saddle inequality holds conditional on every observed history, not
just for opponents whose actions depend on the current state. The missing
bridge is the law of total expectation across histories. At each time the
history type may be different; only its finite law and state projection enter.

The next state marginal must equal the mixture of conditional transition rows.
This is an explicit consistency obligation, not an assumed history-space
construction. The resulting payoff certificates apply to any finite history
trace satisfying that obligation. No Markov assumption on the opponent is
needed. The second section constructs finite-prefix laws of public play and discharges consistency.
It does not construct a probability measure on infinite trajectories.

Reference: Lloyd S. Shapley (1953), Stochastic Games.
https://doi.org/10.1073/pnas.39.10.1095
-/

@[expose] public noncomputable section

open MathEconLib.Probability

namespace MathEconLib.GameTheory.ShapleyTrace

variable {S : Type*} [Fintype S]
variable {H : ℕ → Type*} [∀ t, Fintype (H t)]

/-- The state marginal of a finite history law, expressed using existing finite mixtures. -/
def historyStateMarginal (μ : ∀ t, FinDist (H t)) (state : ∀ t, H t → S)
    (t : ℕ) : FinDist S := by
  classical
  exact FinDist.finMixture (μ t) (fun h ↦ FinDist.pure (state t h))

/-- Observing a function of the state agrees with its expectation over histories. -/
theorem expect_historyStateMarginal (μ : ∀ t, FinDist (H t))
    (state : ∀ t, H t → S) (t : ℕ) (v : S → ℝ) :
    (historyStateMarginal μ state t).expect v =
      (μ t).expect (fun h ↦ v (state t h)) := by
  classical
  rw [historyStateMarginal, FinDist.expect_finMixture]
  simp only [FinDist.expect_pure]

/-- Marginal consistency gives the tower identity for the next state's value. -/
theorem history_value_step (μ : ∀ t, FinDist (H t)) (state : ∀ t, H t → S)
    (row : ∀ t, H t → FinDist S)
    (hflow : ∀ t, historyStateMarginal μ state (t + 1) =
      FinDist.finMixture (μ t) (row t))
    (t : ℕ) (v : S → ℝ) :
    (μ (t + 1)).expect (fun h ↦ v (state (t + 1) h)) =
      (μ t).expect (fun h ↦ (row t h).expect v) := by
  have he := congrArg (fun d : FinDist S ↦ d.expect v) (hflow t)
  rw [expect_historyStateMarginal, FinDist.expect_finMixture] at he
  exact he

/-- A uniform absolute bound survives averaging under a finite law. -/
theorem abs_history_expect_le {X : Type*} [Fintype X] (d : FinDist X)
    (f : X → ℝ) {C : ℝ} (hf : ∀ x, |f x| ≤ C) :
    |d.expect f| ≤ C := by
  have h := d.abs_expect_sub_le_of_forall f (fun _ ↦ 0) (C := C)
    (fun x ↦ by simpa only [sub_zero] using hf x)
  simpa only [FinDist.expect_const, sub_zero] using h

/-- A lower one-step certificate at each history implies the infinite discounted
lower guarantee, even when the rows and rewards vary among histories at the same state. -/
theorem history_discounted_lower (β : ℝ) (hβ : 0 ≤ β) (hβ₁ : β < 1)
    (μ : ∀ t, FinDist (H t)) (state : ∀ t, H t → S)
    (row : ∀ t, H t → FinDist S) (reward : ∀ t, H t → ℝ) (v : S → ℝ)
    (hflow : ∀ t, historyStateMarginal μ state (t + 1) =
      FinDist.finMixture (μ t) (row t))
    {C : ℝ} (hr : ∀ t h, |reward t h| ≤ C)
    (hstep : ∀ t h, v (state t h) ≤ reward t h + β * (row t h).expect v) :
    (μ 0).expect (fun h ↦ v (state 0 h)) ≤
      ∑' t, β ^ t * (μ t).expect (reward t) := by
  apply infinite_horizon_certificate β hβ hβ₁
    (fun t ↦ (μ t).expect (reward t))
    (fun t ↦ (μ t).expect (fun h ↦ v (state t h))) (C := C) (D := ‖v‖)
  · intro t
    exact abs_history_expect_le _ _ (hr t)
  · intro t
    exact abs_history_expect_le _ _ (fun h ↦ by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm v (state t h))
  · intro t
    have he := (μ t).expect_mono _ _ (hstep t)
    change (μ t).expect (fun h ↦ v (state t h)) ≤
      (μ t).expect (reward t + β • (fun h ↦ (row t h).expect v)) at he
    rw [FinDist.expect_add, FinDist.expect_smul] at he
    rw [history_value_step μ state row hflow t v]
    exact he

/-- The dual certificate requires no additional assumptions about the history. -/
theorem history_discounted_upper (β : ℝ) (hβ : 0 ≤ β) (hβ₁ : β < 1)
    (μ : ∀ t, FinDist (H t)) (state : ∀ t, H t → S)
    (row : ∀ t, H t → FinDist S) (reward : ∀ t, H t → ℝ) (v : S → ℝ)
    (hflow : ∀ t, historyStateMarginal μ state (t + 1) =
      FinDist.finMixture (μ t) (row t))
    {C : ℝ} (hr : ∀ t h, |reward t h| ≤ C)
    (hstep : ∀ t h, reward t h + β * (row t h).expect v ≤ v (state t h)) :
    (∑' t, β ^ t * (μ t).expect (reward t)) ≤
      (μ 0).expect (fun h ↦ v (state 0 h)) := by
  apply infinite_horizon_upper β hβ hβ₁
    (fun t ↦ (μ t).expect (reward t))
    (fun t ↦ (μ t).expect (fun h ↦ v (state t h))) (C := C) (D := ‖v‖)
  · intro t
    exact abs_history_expect_le _ _ (hr t)
  · intro t
    exact abs_history_expect_le _ _ (fun h ↦ by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm v (state t h))
  · intro t
    have he := (μ t).expect_mono _ _ (hstep t)
    change (μ t).expect (reward t + β • (fun h ↦ (row t h).expect v)) ≤
      (μ t).expect (fun h ↦ v (state t h)) at he
    rw [FinDist.expect_add, FinDist.expect_smul] at he
    rw [history_value_step μ state row hflow t v]
    exact he

end MathEconLib.GameTheory.ShapleyTrace

namespace MathEconLib.GameTheory.StrategicGame

open MathEconLib.Probability MathEconLib.GameTheory.ShapleyTrace

universe u v

variable {S : Type u} {A : S → Fin 2 → Type v}

/-- A full public history records the initial state and each subsequent source state,
joint action and successor. Inconsistent tuples are allowed in the ambient finite type;
the recursive play law assigns mass only to extensions of its current history. -/
def PlayHistory (S : Type u) (A : S → Fin 2 → Type v) : ℕ → Type (max u v)
  | 0 => ULift.{v} S
  | n + 1 => PlayHistory S A n × (Σ s : S, ((i : Fin 2) → A s i) × S)

noncomputable instance [Fintype S] [∀ s i, Fintype (A s i)] (n : ℕ) :
    Fintype (PlayHistory S A n) := by
  classical
  induction n with
  | zero =>
    exact inferInstanceAs (Fintype (ULift.{v} S))
  | succ n ih =>
    letI := ih
    exact inferInstanceAs
      (Fintype (PlayHistory S A n × (Σ s : S, ((i : Fin 2) → A s i) × S)))

/-- The last observed state of a public history. -/
def playHistoryState : (n : ℕ) → PlayHistory S A n → S
  | 0, h => h.down
  | _ + 1, h => h.2.2.2

/-- Append the realized joint action and next state. -/
def extendPlayHistory (n : ℕ) (h : PlayHistory S A n)
    (a : ∀ i, A (playHistoryState n h) i) (s' : S) : PlayHistory S A (n + 1) :=
  (h, ⟨playHistoryState n h, a, s'⟩)

@[simp] theorem playHistoryState_extend (n : ℕ) (h : PlayHistory S A n)
    (a : ∀ i, A (playHistoryState n h) i) (s' : S) :
    playHistoryState (n + 1) (extendPlayHistory n h a s') = s' := rfl

variable [Fintype S] [∀ s i, Fintype (A s i)]

/-- Behavioral strategies choose independent mixed actions conditional on the entire public
history, including all past joint actions. No Markov restriction is imposed. -/
abbrev HistoryProfile (A : S → Fin 2 → Type v) :=
  (n : ℕ) → (h : PlayHistory S A n) → FiniteMixedStrategy (A (playHistoryState n h))

variable (P : ∀ s, (∀ i, A s i) → FinDist S)
variable (r : ∀ s, (∀ i, A s i) → ℝ)

/-- Conditional law of the next state given a full public history. -/
def historyTransition (σ : HistoryProfile A) (n : ℕ) (h : PlayHistory S A n) :
    FinDist S := by
  classical
  exact FinDist.finMixture (FinDist.productD (σ n h)) (P (playHistoryState n h))

/-- Conditional reward at a history. -/
def historyReward (σ : HistoryProfile A) (n : ℕ) (h : PlayHistory S A n) : ℝ := by
  classical
  exact (FinDist.productD (σ n h)).expect (r (playHistoryState n h))

/-- Sample the joint action, then the successor state, then record both. -/
def historyExtensionLaw (σ : HistoryProfile A) (n : ℕ) (h : PlayHistory S A n) :
    FinDist (PlayHistory S A (n + 1)) := by
  classical
  exact FinDist.finMixture (FinDist.productD (σ n h)) (fun a ↦
    FinDist.finMixture (P (playHistoryState n h) a) (fun s' ↦
      FinDist.pure (extendPlayHistory n h a s')))

/-- Recursively construct the finite law of public play. No arbitrary law or marginal
consistency is supplied by the caller. -/
def publicPlayLaw (σ : HistoryProfile A) (μ : FinDist S) :
    (n : ℕ) → FinDist (PlayHistory S A n)
  | 0 => by
    classical
    exact FinDist.finMixture μ (fun s ↦ FinDist.pure (ULift.up s))
  | n + 1 => FinDist.finMixture (publicPlayLaw σ μ n) (historyExtensionLaw P σ n)

/-- The initial history law has the specified initial state distribution in expectation. -/
theorem expect_publicPlayLaw_zero (σ : HistoryProfile A) (μ : FinDist S) (w : S → ℝ) :
    (publicPlayLaw P σ μ 0).expect (fun h ↦ w (playHistoryState 0 h)) = μ.expect w := by
  classical
  rw [publicPlayLaw, FinDist.expect_finMixture]
  simp only [FinDist.expect_pure, playHistoryState]

/-- Projecting a history extension onto the successor state recovers the conditional row. -/
theorem historyExtensionLaw_state (σ : HistoryProfile A) (n : ℕ)
    (h : PlayHistory S A n) :
    FinDist.finMixture (historyExtensionLaw P σ n h)
        (fun h' ↦ FinDist.pure (playHistoryState (n + 1) h')) =
      historyTransition P σ n h := by
  classical
  unfold historyExtensionLaw historyTransition
  rw [FinDist.finMixture_assoc]
  congr 1
  funext a
  rw [FinDist.finMixture_assoc]
  simp only [FinDist.finMixture_pure_left, playHistoryState_extend,
    FinDist.finMixture_pure_right]

/-- Marginal consistency is a theorem of the constructed history law, not a hypothesis. -/
theorem publicPlayLaw_flow (σ : HistoryProfile A) (μ : FinDist S) (n : ℕ) :
    historyStateMarginal (publicPlayLaw P σ μ) playHistoryState (n + 1) =
      FinDist.finMixture (publicPlayLaw P σ μ n) (historyTransition P σ n) := by
  classical
  rw [historyStateMarginal, publicPlayLaw, FinDist.finMixture_assoc]
  congr 1
  funext h
  exact historyExtensionLaw_state P σ n h

/-- The conditional stage payoff is immediate reward plus discounted next-state value. -/
theorem history_stage_identity (σ : HistoryProfile A) (β : NNReal) (w : S → ℝ)
    (n : ℕ) (h : PlayHistory S A n) :
    (continuationGame P r β w (playHistoryState n h)).finiteExpectedPayoff 0 (σ n h) =
      historyReward r σ n h + (β : ℝ) * (historyTransition P σ n h).expect w := by
  classical
  unfold finiteExpectedPayoff historyReward historyTransition continuationGame
  simp only [ite_true, FinDist.expect_finMixture]
  let d := FinDist.productD (σ n h)
  let f : (∀ i, A (playHistoryState n h) i) → ℝ :=
    fun a ↦ (P (playHistoryState n h) a).expect w
  change d.expect (r (playHistoryState n h) + (β : ℝ) • f) =
    d.expect (r (playHistoryState n h)) + (β : ℝ) • d.expect f
  rw [FinDist.expect_add, FinDist.expect_smul]

/-- Discounted expected reward against behavioral public-history strategies.
This is an infinite sum of finite-prefix expectations, not a constructed measure
on infinite trajectories. Bounded finite stage rewards and discount below one
ensure the sum converges by geometric comparison. -/
def publicHistoryPayoff (β : NNReal) (σ : HistoryProfile A) (μ : FinDist S) : ℝ :=
  ∑' n, (β : ℝ)^n * (publicPlayLaw P σ μ n).expect (historyReward r σ n)

/-- The lower guarantee for an actual history strategy, with flow discharged internally. -/
theorem publicHistoryPayoff_lower (β : NNReal) (hβ : β < 1)
    (σ : HistoryProfile A) (μ : FinDist S) (w : S → ℝ) {C : ℝ}
    (hr : ∀ s a, |r s a| ≤ C)
    (hs : ∀ n h, w (playHistoryState n h) ≤
      (continuationGame P r β w (playHistoryState n h)).finiteExpectedPayoff 0 (σ n h)) :
    μ.expect w ≤ publicHistoryPayoff P r β σ μ := by
  classical
  have hb : ∀ n h, |historyReward r σ n h| ≤ C := by
    intro n h
    unfold historyReward
    exact abs_history_expect_le _ _ (hr (playHistoryState n h))
  have ht := history_discounted_lower (β : ℝ) β.coe_nonneg (by exact_mod_cast hβ)
    (publicPlayLaw P σ μ) playHistoryState (historyTransition P σ) (historyReward r σ) w
    (publicPlayLaw_flow P σ μ) hb (fun n h ↦ by
      rw [← history_stage_identity P r σ β w n h]
      exact hs n h)
  rw [expect_publicPlayLaw_zero] at ht
  exact ht

/-- The upper guarantee for an actual history strategy. -/
theorem publicHistoryPayoff_upper (β : NNReal) (hβ : β < 1)
    (σ : HistoryProfile A) (μ : FinDist S) (w : S → ℝ) {C : ℝ}
    (hr : ∀ s a, |r s a| ≤ C)
    (hs : ∀ n h,
      (continuationGame P r β w (playHistoryState n h)).finiteExpectedPayoff 0 (σ n h) ≤
        w (playHistoryState n h)) :
    publicHistoryPayoff P r β σ μ ≤ μ.expect w := by
  classical
  have hb : ∀ n h, |historyReward r σ n h| ≤ C := by
    intro n h
    unfold historyReward
    exact abs_history_expect_le _ _ (hr (playHistoryState n h))
  have ht := history_discounted_upper (β : ℝ) β.coe_nonneg (by exact_mod_cast hβ)
    (publicPlayLaw P σ μ) playHistoryState (historyTransition P σ) (historyReward r σ) w
    (publicPlayLaw_flow P σ μ) hb (fun n h ↦ by
      rw [← history_stage_identity P r σ β w n h]
      exact hs n h)
  rw [expect_publicPlayLaw_zero] at ht
  exact ht

/-- A single stationary profile brackets the payoff against every behavioral strategy of
either opponent, including strategies depending on all observed past actions. -/
def HasPublicHistoryValue (β : NNReal) (w : S → ℝ) : Prop :=
  ∃ σ : ∀ s, FiniteMixedStrategy (A s), ∀ μ : FinDist S,
    (∀ τ : ∀ n (h : PlayHistory S A n), FinDist (A (playHistoryState n h) 0),
      publicHistoryPayoff P r β
        (fun n h ↦ Function.update (σ (playHistoryState n h)) 0 (τ n h)) μ ≤ μ.expect w) ∧
    ∀ τ : ∀ n (h : PlayHistory S A n), FinDist (A (playHistoryState n h) 1),
      μ.expect w ≤ publicHistoryPayoff P r β
        (fun n h ↦ Function.update (σ (playHistoryState n h)) 1 (τ n h)) μ

variable [∀ s i, Nonempty (A s i)]

/-- The Shapley fixed point has stationary security strategies against arbitrary
public-history behavioral opponents. Finite action spaces may depend on the state. -/
theorem shapley_hasPublicHistoryValue (β : NNReal) (hβ : β < 1)
    (w : S → ℝ) (hw : shapley P r β w = w) :
    HasPublicHistoryValue P r β w := by
  classical
  let f : (Σ s, (∀ i, A s i)) → ℝ := fun x ↦ |r x.1 x.2|
  have hr (s : S) (a : ∀ i, A s i) : |r s a| ≤ ∑ x, f x :=
    Finset.single_le_sum (f := f) (fun x _ ↦ abs_nonneg (r x.1 x.2))
      (Finset.mem_univ (⟨s, a⟩ : Σ s, (∀ i, A s i)))
  obtain ⟨σ, hσ⟩ := exists_stationary_shapley_saddle P r β hw
  refine ⟨σ, fun μ ↦ ⟨?_, ?_⟩⟩
  · intro τ
    exact publicHistoryPayoff_upper P r β hβ _ μ w hr
      (fun n h ↦ (hσ (playHistoryState n h)).1 (τ n h))
  · intro τ
    exact publicHistoryPayoff_lower P r β hβ _ μ w hr
      (fun n h ↦ (hσ (playHistoryState n h)).2 (τ n h))

/-- Existence and uniqueness of the operational discounted value, without assuming
the fixed-point equation in its characterization. Uniqueness crosses the two stationary
security profiles and tests every point-mass initial law. -/
theorem existsUnique_publicHistoryGameValue (β : NNReal) (hβ : β < 1) :
    ∃! w : S → ℝ, HasPublicHistoryValue P r β w := by
  classical
  obtain ⟨w, hw, _⟩ := existsUnique_shapley_fixed P r β hβ
  have hv := shapley_hasPublicHistoryValue P r β hβ w hw
  refine ⟨w, hv, fun z hz ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := hv
  obtain ⟨τ, hτ⟩ := hz
  have cross (x y : ∀ s, FiniteMixedStrategy (A s)) :
      (fun n (h : PlayHistory S A n) ↦
        Function.update (x (playHistoryState n h)) 1 (y (playHistoryState n h) 1)) =
      (fun n (h : PlayHistory S A n) ↦
        Function.update (y (playHistoryState n h)) 0 (x (playHistoryState n h) 0)) := by
    funext n h i
    fin_cases i <;> simp
  funext s
  let μ := FinDist.pure s
  have hwUp := (hσ μ).1 (fun n h ↦ τ (playHistoryState n h) 0)
  have hzLo := (hτ μ).2 (fun n h ↦ σ (playHistoryState n h) 1)
  have hzUp := (hτ μ).1 (fun n h ↦ σ (playHistoryState n h) 0)
  have hwLo := (hσ μ).2 (fun n h ↦ τ (playHistoryState n h) 1)
  rw [← cross τ σ] at hwUp
  rw [← cross σ τ] at hzUp
  simpa only [μ, FinDist.expect_pure] using
    le_antisymm (hzLo.trans hwUp) (hwLo.trans hzUp)

end MathEconLib.GameTheory.StrategicGame
