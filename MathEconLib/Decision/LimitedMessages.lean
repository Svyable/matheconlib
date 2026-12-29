/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (with AI assistance)
-/
module

public import MathEconLib.Decision.BlackwellGarbling
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The value of information through a limited number of messages

A decision maker does not see the signal of a finite experiment, only one of
`k` messages computed from it.  `messageValue p E u k` is the best value over
all ways of merging the signals into `k` messages, `experimentValue p E u` is
the value of the signal itself, and `priorValue p u` is the value of acting
without information.  How much of the gain from information do `k` messages
keep, whatever the decision problem?

## Main results

* `share_mul_gain_le_messageValue_sub`: with `m` signals, `k` messages keep at
  least the fraction `(k - 1) / m` of the gain over acting blind.
* `isGreatest_share`: for every prior with full support on `n > k` states,
  `(k - 1) / n` is the largest such constant when the signal is the state.
  At `k = n` the share jumps to `1` (`messageValue_card`).
* `share_mul_experimentValue_le_messageValue`, `isGreatest_share_of_nonneg`:
  for nonnegative payoffs, and without subtracting the value of acting blind,
  the exact share is `k / n`.
* `exists_menu_eq_messageValue`, `sum_sup'_le_messageValue`: `k` messages are
  worth exactly as much as seeing the signal and choosing from the best menu of
  `k` actions.
* `experimentValue_le_messageValue_of_isGarbling`: random messages do not help.

The bound is proved by keeping the uninformed optimal action and adding the
`k - 1` actions that gain the most; the best `j` of `m` nonnegative numbers
carry at least the fraction `j / m` of their sum (`exists_card_eq_mul_sum_le`).
It is attained by `betOrPass`: a safe action, and one bet on each state that
loses in every other state what it wins in its own.  One message must then be
spent on passing, which is where the `- 1` comes from.

## Relation to the literature

That merging signals is a garbling and cannot raise value is Blackwell's.  The
greedy averaging step is folklore.  For Bayesian persuasion, Aybas and Turkel
bound the loss from giving up one message, which is the case `n = k + 1` of the
share `(k - 1) / n`; applying their bound repeatedly gives
`k * (k - 1) / (n * (n - 1))`.  We are not aware of a published statement of the
exact share for `k < n - 1`.

## References

* David Blackwell (1951), "Comparison of Experiments", *Proceedings of the
  Second Berkeley Symposium on Mathematical Statistics and Probability*,
  93--102.
* Yunus C. Aybas and Eray Turkel (2019), "Persuasion with Coarse
  Communication", <https://arxiv.org/abs/1910.13547>.
-/

@[expose] public section

namespace MathEconLib.Decision

open Finset

variable {Θ X Y A : Type*} [Fintype Θ] [Fintype X] [Fintype Y] [Fintype A] [Nonempty A]

namespace FiniteExperiment

/-- The experiment that reports only the message `c x` after signal `x`. -/
def coarsen [DecidableEq Y] (E : FiniteExperiment Θ X) (c : X → Y) : FiniteExperiment Θ Y where
  kernel θ y := ∑ x with c x = y, E.kernel θ x
  kernel_nonneg θ _ := Finset.sum_nonneg fun x _ ↦ E.kernel_nonneg θ x
  kernel_sum_one θ := by
    rw [Finset.sum_fiberwise]
    exact E.kernel_sum_one θ

/-- The experiment that reveals the state. -/
def full (Θ : Type*) [Fintype Θ] [DecidableEq Θ] : FiniteExperiment Θ Θ where
  kernel θ x := if x = θ then 1 else 0
  kernel_nonneg θ x := by split_ifs <;> norm_num
  kernel_sum_one θ := by simp

/-- The experiment with joint weights `P x θ` of signal `x` and state `θ`. Its prior is
`fun θ ↦ ∑ x, P x θ`. -/
noncomputable def ofJoint (P : X → Θ → ℝ) (hP : ∀ x θ, 0 ≤ P x θ)
    (hpos : ∀ θ, 0 < ∑ x, P x θ) : FiniteExperiment Θ X where
  kernel θ x := P x θ / ∑ x, P x θ
  kernel_nonneg θ x := div_nonneg (hP x θ) (hpos θ).le
  kernel_sum_one θ := by rw [← Finset.sum_div, div_self (hpos θ).ne']

end FiniteExperiment

theorem signalPayoff_ofJoint {A : Type*} (P : X → Θ → ℝ) (hP : ∀ x θ, 0 ≤ P x θ)
    (hpos : ∀ θ, 0 < ∑ x, P x θ) (u : Θ → A → ℝ) (x : X) (a : A) :
    signalPayoff (fun θ ↦ ∑ x, P x θ) (FiniteExperiment.ofJoint P hP hpos) u x a =
      ∑ θ, P x θ * u θ a := by
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  rw [FiniteExperiment.ofJoint, mul_div_cancel₀ _ (hpos θ).ne']

omit [Fintype Θ] in
/-- Reporting a function of the signal is a garbling. -/
theorem isGarbling_coarsen [DecidableEq Y] (E : FiniteExperiment Θ X) (c : X → Y) :
    IsGarbling E (E.coarsen c) := by
  refine ⟨fun x y ↦ if c x = y then 1 else 0, fun x y ↦ ?_, fun x ↦ ?_, fun θ y ↦ ?_⟩
  · dsimp only
    split_ifs <;> norm_num
  · simp
  · simp [FiniteExperiment.coarsen, Finset.sum_filter]

/-- The best expected payoff without any information. -/
def priorValue (p : Θ → ℝ) (u : Θ → A → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun a ↦ ∑ θ, p θ * u θ a

/-- The value of experiment `E` when the observer may pass on only one of `k`
messages: the best value over all maps from signals to `k` messages. -/
noncomputable def messageValue (p : Θ → ℝ) (E : FiniteExperiment Θ X) (u : Θ → A → ℝ)
    (k : ℕ) : ℝ :=
  ⨆ c : X → Fin k, experimentValue p (E.coarsen c) u

section Menus

variable (p : Θ → ℝ) (E : FiniteExperiment Θ X) (u : Θ → A → ℝ)

omit [Fintype A] [Nonempty A] in
/-- The signal payoffs of one action add up to its payoff without information. -/
theorem sum_signalPayoff (a : A) : ∑ x, signalPayoff p E u x a = ∑ θ, p θ * u θ a := by
  simp only [signalPayoff]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum, E.kernel_sum_one, mul_one]

omit [Fintype A] [Nonempty A] in
theorem signalPayoff_coarsen [DecidableEq Y] (c : X → Y) (y : Y) (a : A) :
    signalPayoff p (E.coarsen c) u y a = ∑ x with c x = y, signalPayoff p E u x a := by
  simp only [signalPayoff, FiniteExperiment.coarsen]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]

/-- Obeying any plan `d` after message `c x` gives at most the value of the messages. -/
theorem sum_plan_le_experimentValue_coarsen [DecidableEq Y] (c : X → Y) (d : Y → A) :
    ∑ x, signalPayoff p E u x (d (c x)) ≤ experimentValue p (E.coarsen c) u := by
  calc ∑ x, signalPayoff p E u x (d (c x))
      = ∑ y, ∑ x with c x = y, signalPayoff p E u x (d (c x)) := by
        rw [Finset.sum_fiberwise]
    _ = ∑ y, signalPayoff p (E.coarsen c) u y (d y) := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [signalPayoff_coarsen]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [(Finset.mem_filter.1 hx).2]
    _ ≤ _ := Finset.sum_le_sum fun y _ ↦ signalPayoff_le_sup p (E.coarsen c) u y (d y)

/-- Some plan attains the value of the messages. -/
theorem exists_plan_eq_experimentValue_coarsen [DecidableEq Y] (c : X → Y) :
    ∃ d : Y → A, experimentValue p (E.coarsen c) u = ∑ x, signalPayoff p E u x (d (c x)) := by
  have h (y : Y) := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset A))
    ⟨Classical.arbitrary A, Finset.mem_univ _⟩ (signalPayoff p (E.coarsen c) u y)
  choose d _ hd using h
  refine ⟨d, ?_⟩
  calc experimentValue p (E.coarsen c) u
      = ∑ y, signalPayoff p (E.coarsen c) u y (d y) := Finset.sum_congr rfl fun y _ ↦ hd y
    _ = ∑ y, ∑ x with c x = y, signalPayoff p E u x (d (c x)) := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [signalPayoff_coarsen]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [(Finset.mem_filter.1 hx).2]
    _ = _ := by rw [Finset.sum_fiberwise]

theorem experimentValue_coarsen_le_messageValue {k : ℕ} (c : X → Fin k) :
    experimentValue p (E.coarsen c) u ≤ messageValue p E u k :=
  le_ciSup (f := fun c : X → Fin k ↦ experimentValue p (E.coarsen c) u)
    (Set.finite_range _).bddAbove c

/-- Messages never beat the signals they summarize. -/
theorem messageValue_le_experimentValue {k : ℕ} (hk : 0 < k) :
    messageValue p E u k ≤ experimentValue p E u := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  exact ciSup_le fun c ↦ experimentValue_le_of_isGarbling p u (isGarbling_coarsen E c)

/-- **A menu of `k` actions is worth at most `k` messages.** The messages name the
action to take. -/
theorem sum_sup'_le_messageValue {k : ℕ} (D : Finset A) (hD : D.Nonempty) (hk : D.card ≤ k) :
    ∑ x, D.sup' hD (signalPayoff p E u x) ≤ messageValue p E u k := by
  classical
  have h (x : X) := Finset.exists_mem_eq_sup' hD (signalPayoff p E u x)
  choose b hbD hb using h
  let e : D → Fin k := fun a ↦ Fin.castLE hk (D.equivFin a)
  have he : Function.Injective e :=
    (Fin.castLE_injective hk).comp D.equivFin.injective
  have : Nonempty D := hD.to_subtype
  let d : Fin k → A := fun i ↦ ((Function.invFun e i : D) : A)
  have hd (x : X) : d (e ⟨b x, hbD x⟩) = b x := by
    simp [d, Function.leftInverse_invFun he _]
  calc ∑ x, D.sup' hD (signalPayoff p E u x)
      = ∑ x, signalPayoff p E u x (d (e ⟨b x, hbD x⟩)) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [hd, hb]
    _ ≤ experimentValue p (E.coarsen fun x ↦ e ⟨b x, hbD x⟩) u :=
        sum_plan_le_experimentValue_coarsen p E u (fun x ↦ e ⟨b x, hbD x⟩) d
    _ ≤ _ := experimentValue_coarsen_le_messageValue p E u _

/-- **`k` messages are worth exactly the best menu of `k` actions.** -/
theorem exists_menu_eq_messageValue {k : ℕ} (hk : 0 < k) :
    ∃ (D : Finset A) (hD : D.Nonempty), D.card ≤ k ∧
      messageValue p E u k = ∑ x, D.sup' hD (signalPayoff p E u x) := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨c, hc⟩ := exists_eq_ciSup_of_finite
    (f := fun c : X → Fin k ↦ experimentValue p (E.coarsen c) u)
  obtain ⟨d, hd⟩ := exists_plan_eq_experimentValue_coarsen p E u c
  have hD : (Finset.univ.image d).Nonempty := Finset.univ_nonempty.image d
  have hcard : (Finset.univ.image d).card ≤ k := by
    simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := d)
  refine ⟨_, hD, hcard, le_antisymm ?_ (sum_sup'_le_messageValue p E u _ hD hcard)⟩
  rw [messageValue, ← hc, hd]
  exact Finset.sum_le_sum fun x _ ↦
    Finset.le_sup' _ (Finset.mem_image_of_mem d (Finset.mem_univ _))

/-- To bound the value of `k` messages it is enough to bound every menu of `k` actions. -/
theorem messageValue_le_of_menu {k : ℕ} (hk : 0 < k) {b : ℝ}
    (h : ∀ (D : Finset A) (hD : D.Nonempty), D.card ≤ k →
      ∑ x, D.sup' hD (signalPayoff p E u x) ≤ b) :
    messageValue p E u k ≤ b := by
  obtain ⟨D, hD, hcard, hV⟩ := exists_menu_eq_messageValue p E u hk
  exact hV ▸ h D hD hcard

theorem priorValue_le_messageValue {k : ℕ} (hk : 0 < k) :
    priorValue p u ≤ messageValue p E u k := by
  refine Finset.sup'_le _ _ fun a _ ↦ ?_
  have h := sum_sup'_le_messageValue p E u (k := k) {a} (Finset.singleton_nonempty a)
    (by simpa using Nat.succ_le_of_lt hk)
  simpa only [Finset.sup'_singleton, sum_signalPayoff] using h

/-- One message carries no information. -/
theorem messageValue_one : messageValue p E u 1 = priorValue p u := by
  refine le_antisymm (messageValue_le_of_menu p E u one_pos fun D hD hcard ↦ ?_)
    (priorValue_le_messageValue p E u one_pos)
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 (le_antisymm hcard hD.card_pos)
  simp only [Finset.sup'_singleton, sum_signalPayoff]
  exact Finset.le_sup' (fun a ↦ ∑ θ, p θ * u θ a) (Finset.mem_univ a)

theorem messageValue_mono {j k : ℕ} (hj : 0 < j) (hjk : j ≤ k) :
    messageValue p E u j ≤ messageValue p E u k :=
  messageValue_le_of_menu p E u hj fun D hD hcard ↦
    sum_sup'_le_messageValue p E u D hD (hcard.trans hjk)

/-- As many messages as signals lose nothing. -/
theorem messageValue_card [Nonempty X] :
    messageValue p E u (Fintype.card X) = experimentValue p E u := by
  classical
  refine le_antisymm (messageValue_le_experimentValue p E u Fintype.card_pos) ?_
  have h (x : X) := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset A))
    ⟨Classical.arbitrary A, Finset.mem_univ _⟩ (signalPayoff p E u x)
  choose b _ hb using h
  have hD : (Finset.univ.image b).Nonempty := Finset.univ_nonempty.image b
  refine le_trans ?_ (sum_sup'_le_messageValue p E u _ hD Finset.card_image_le)
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [hb]
  exact Finset.le_sup' _ (Finset.mem_image_of_mem b (Finset.mem_univ _))

/-- **Random messages do not help.** Any experiment with `k` signals that garbles `E` is
worth at most `k` deterministic messages about `E`. -/
theorem experimentValue_le_messageValue_of_isGarbling {k : ℕ} (hk : 0 < k)
    {F : FiniteExperiment Θ (Fin k)} (h : IsGarbling E F) :
    experimentValue p F u ≤ messageValue p E u k := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨M, hM0, hM1, hF⟩ := h
  have h (y : Fin k) := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset A))
    ⟨Classical.arbitrary A, Finset.mem_univ _⟩ (signalPayoff p F u y)
  choose d _ hd using h
  have hD : (Finset.univ.image d).Nonempty := Finset.univ_nonempty.image d
  have hcard : (Finset.univ.image d).card ≤ k := by
    simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := d)
  refine le_trans ?_ (sum_sup'_le_messageValue p E u _ hD hcard)
  calc experimentValue p F u = ∑ y, signalPayoff p F u y (d y) :=
        Finset.sum_congr rfl fun y _ ↦ hd y
    _ = ∑ y, ∑ x, M x y * signalPayoff p E u x (d y) := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        simp only [signalPayoff, hF, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun θ _ ↦ by ring
    _ = ∑ x, ∑ y, M x y * signalPayoff p E u x (d y) := Finset.sum_comm
    _ ≤ ∑ x, ∑ y, M x y * (Finset.univ.image d).sup' hD (signalPayoff p E u x) := by
        refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
        exact mul_le_mul_of_nonneg_left
          (Finset.le_sup' _ (Finset.mem_image_of_mem d (Finset.mem_univ _))) (hM0 x y)
    _ = _ := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← Finset.sum_mul, hM1, one_mul]

end Menus

/-- Some `j` of finitely many numbers add up to at least the fraction `j / m` of the total. -/
theorem exists_card_eq_mul_sum_le (h : X → ℝ) {j : ℕ} (hj : j ≤ Fintype.card X) :
    ∃ T : Finset X, T.card = j ∧ (j : ℝ) * ∑ x, h x ≤ Fintype.card X * ∑ x ∈ T, h x := by
  classical
  induction hj using Nat.decreasingInduction with
  | self => exact ⟨Finset.univ, rfl, le_rfl⟩
  | of_succ i _ ih =>
    obtain ⟨T, hT, hle⟩ := ih
    have hne : T.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨x, hx, hmin⟩ := T.exists_min_image h hne
    refine ⟨T.erase x, by rw [Finset.card_erase_of_mem hx, hT]; rfl, ?_⟩
    have h1 : ((i + 1 : ℕ) : ℝ) * h x ≤ ∑ y ∈ T, h y := by
      rw [← hT, ← nsmul_eq_mul]
      exact Finset.card_nsmul_le_sum T h (h x) hmin
    have h2 := Finset.add_sum_erase T h hx
    push_cast at h1 hle
    have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hm : (0 : ℝ) ≤ Fintype.card X := by positivity
    have h3 : (i : ℝ) * ∑ y ∈ T, h y ≤ (i + 1) * ∑ y ∈ T.erase x, h y := by
      nlinarith
    refine le_of_mul_le_mul_left ?_ hi
    calc ((i : ℝ) + 1) * (i * ∑ y, h y) = i * ((i + 1) * ∑ y, h y) := by ring
      _ ≤ i * (Fintype.card X * ∑ y ∈ T, h y) := by gcongr
      _ = Fintype.card X * (i * ∑ y ∈ T, h y) := by ring
      _ ≤ Fintype.card X * ((i + 1) * ∑ y ∈ T.erase x, h y) := by gcongr
      _ = _ := by ring

section Share

variable (p : Θ → ℝ) (E : FiniteExperiment Θ X) (u : Θ → A → ℝ)

/-- **The guaranteed share of the value of information.** With `m` signals, `k` messages keep
at least the fraction `(k - 1) / m` of the gain over acting without information. -/
theorem share_mul_gain_le_messageValue_sub {k : ℕ} (hk : 0 < k) (hkm : k ≤ Fintype.card X) :
    ((k : ℝ) - 1) / Fintype.card X * (experimentValue p E u - priorValue p u) ≤
      messageValue p E u k - priorValue p u := by
  classical
  obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset A))
    Finset.univ_nonempty (fun a ↦ ∑ θ, p θ * u θ a)
  have h (x : X) := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset A))
    ⟨Classical.arbitrary A, Finset.mem_univ _⟩ (signalPayoff p E u x)
  choose b _ hb using h
  let g : X → ℝ := fun x ↦ signalPayoff p E u x (b x) - signalPayoff p E u x a₀
  have hprior : priorValue p u = ∑ x, signalPayoff p E u x a₀ := by
    rw [sum_signalPayoff]; exact ha₀
  have hfull : experimentValue p E u = ∑ x, signalPayoff p E u x (b x) :=
    Finset.sum_congr rfl fun x _ ↦ hb x
  have hgain : experimentValue p E u - priorValue p u = ∑ x, g x := by
    rw [hfull, hprior, ← Finset.sum_sub_distrib]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨T, hT, hle⟩ := exists_card_eq_mul_sum_le g (show j ≤ Fintype.card X by omega)
  have hD : (insert a₀ (T.image b)).Nonempty := Finset.insert_nonempty _ _
  have hcard : (insert a₀ (T.image b)).card ≤ j + 1 := by
    refine (Finset.card_insert_le _ _).trans ?_
    have := Finset.card_image_le (s := T) (f := b)
    omega
  have hmenu := sum_sup'_le_messageValue p E u _ hD hcard
  have hlow : ∑ x, signalPayoff p E u x a₀ + ∑ x ∈ T, g x ≤
      ∑ x, (insert a₀ (T.image b)).sup' hD (signalPayoff p E u x) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ T)
      (fun x ↦ (insert a₀ (T.image b)).sup' hD (signalPayoff p E u x)),
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ T)
      (fun x ↦ signalPayoff p E u x a₀)]
    have e : Finset.univ.filter (· ∈ T) = T := by ext; simp
    rw [e]
    have h1 : ∑ x ∈ T, signalPayoff p E u x a₀ + ∑ x ∈ T, g x ≤
        ∑ x ∈ T, (insert a₀ (T.image b)).sup' hD (signalPayoff p E u x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x hx ↦ ?_
      simp only [g, add_sub_cancel]
      exact Finset.le_sup' _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem b hx))
    have h2 : ∑ x with x ∉ T, signalPayoff p E u x a₀ ≤
        ∑ x with x ∉ T, (insert a₀ (T.image b)).sup' hD (signalPayoff p E u x) :=
      Finset.sum_le_sum fun x _ ↦ Finset.le_sup' _ (Finset.mem_insert_self _ _)
    linarith
  have hm : (0 : ℝ) < Fintype.card X := by
    exact_mod_cast (lt_of_lt_of_le hk hkm)
  rw [hgain, div_mul_eq_mul_div, div_le_iff₀ hm]
  push_cast
  rw [add_sub_cancel_right]
  have : ∑ x ∈ T, g x ≤ messageValue p E u (j + 1) - priorValue p u := by
    rw [hprior]; linarith
  nlinarith

/-- **The guaranteed share for nonnegative payoffs.** Without subtracting the value of acting
blind, `k` messages keep at least the fraction `k / m`. -/
theorem share_mul_experimentValue_le_messageValue (hp : ∀ θ, 0 ≤ p θ) (hu : ∀ θ a, 0 ≤ u θ a)
    {k : ℕ} (hk : 0 < k) (hkm : k ≤ Fintype.card X) :
    (k : ℝ) / Fintype.card X * experimentValue p E u ≤ messageValue p E u k := by
  classical
  have h (x : X) := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset A))
    ⟨Classical.arbitrary A, Finset.mem_univ _⟩ (signalPayoff p E u x)
  choose b _ hb using h
  have hfull : experimentValue p E u = ∑ x, signalPayoff p E u x (b x) :=
    Finset.sum_congr rfl fun x _ ↦ hb x
  have h0 (x : X) (a : A) : 0 ≤ signalPayoff p E u x a :=
    Finset.sum_nonneg fun θ _ ↦ mul_nonneg (mul_nonneg (hp θ) (E.kernel_nonneg θ x)) (hu θ a)
  obtain ⟨T, hT, hle⟩ := exists_card_eq_mul_sum_le (fun x ↦ signalPayoff p E u x (b x)) hkm
  have hTne : T.Nonempty := Finset.card_pos.1 (by omega)
  have hD : (T.image b).Nonempty := hTne.image b
  have hmenu := sum_sup'_le_messageValue p E u _ hD
    ((Finset.card_image_le (s := T) (f := b)).trans hT.le)
  have hlow : ∑ x ∈ T, signalPayoff p E u x (b x) ≤
      ∑ x, (T.image b).sup' hD (signalPayoff p E u x) := by
    refine (Finset.sum_le_sum (g := fun x ↦ (T.image b).sup' hD (signalPayoff p E u x))
      fun x hx ↦ Finset.le_sup' _ (Finset.mem_image_of_mem b hx)).trans ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) fun x _ _ ↦ ?_
    obtain ⟨a, ha⟩ := hD
    exact (h0 x a).trans (Finset.le_sup' _ ha)
  have hm : (0 : ℝ) < Fintype.card X := by
    exact_mod_cast (lt_of_lt_of_le hk hkm)
  rw [hfull, div_mul_eq_mul_div, div_le_iff₀ hm]
  nlinarith

end Share

section BetOrPass

variable (p : Θ → ℝ) (E : FiniteExperiment Θ X) (u : Θ → Option X → ℝ)
  {b : X → ℝ} {γ : ℝ}

/-- A decision problem in which the right bet gains `γ` over passing and every wrong bet loses
at least `γ`: with `k` messages, `k - 1` bets are worth making. -/
theorem messageValue_eq_of_bets (hγ : 0 ≤ γ) (hnone : ∀ x, signalPayoff p E u x none = b x)
    (hright : ∀ x, signalPayoff p E u x (some x) = b x + γ)
    (hwrong : ∀ x i, i ≠ x → signalPayoff p E u x (some i) ≤ b x - γ)
    {k : ℕ} (hk : 0 < k) (hkm : k < Fintype.card X) :
    messageValue p E u k = ∑ x, b x + ((k : ℝ) - 1) * γ := by
  classical
  refine le_antisymm (messageValue_le_of_menu p E u hk fun D hD hcard ↦ ?_) ?_
  · let S : Finset X := Finset.univ.filter fun x ↦ some x ∈ D
    have hS : (S.image some).card = S.card :=
      Finset.card_image_of_injective _ (Option.some_injective _)
    have hSD : S.image some ⊆ D := by
      intro a ha
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
      exact (Finset.mem_filter.1 hx).2
    by_cases hD0 : none ∈ D
    · have hlt : S.card + 1 ≤ D.card := by
        rw [← hS]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hSD, fun h ↦ ?_⟩)
        rw [← h] at hD0
        simp at hD0
      calc ∑ x, D.sup' hD (signalPayoff p E u x)
          ≤ ∑ x, (b x + if x ∈ S then γ else 0) := by
            refine Finset.sum_le_sum fun x _ ↦ Finset.sup'_le _ _ fun a ha ↦ ?_
            cases a with
            | none => rw [hnone]; split_ifs <;> linarith
            | some i =>
              by_cases hi : i = x
              · subst hi
                have : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩
                rw [hright, ite_eq_left this]
              · have := hwrong x i hi
                split_ifs <;> linarith
        _ = ∑ x, b x + S.card * γ := by simp [Finset.sum_add_distrib]
        _ ≤ ∑ x, b x + ((k : ℝ) - 1) * γ := by
            have : (S.card : ℝ) + 1 ≤ k := by exact_mod_cast hlt.trans hcard
            gcongr
            linarith
    · have hle : S.card ≤ D.card := hS ▸ Finset.card_le_card hSD
      calc ∑ x, D.sup' hD (signalPayoff p E u x)
          ≤ ∑ x, (b x + ((if x ∈ S then 2 * γ else 0) - γ)) := by
            refine Finset.sum_le_sum fun x _ ↦ Finset.sup'_le _ _ fun a ha ↦ ?_
            cases a with
            | none => exact absurd ha hD0
            | some i =>
              by_cases hi : i = x
              · subst hi
                have : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩
                rw [hright, ite_eq_left this]; linarith
              · have := hwrong x i hi
                split_ifs <;> linarith
        _ = ∑ x, b x + (S.card * 2 - Fintype.card X) * γ := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_mem,
              Finset.univ_inter, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
        _ ≤ ∑ x, b x + ((k : ℝ) - 1) * γ := by
            have h1 : (S.card : ℝ) ≤ k := by exact_mod_cast hle.trans hcard
            have h2 : (k : ℝ) + 1 ≤ Fintype.card X := by exact_mod_cast hkm
            have h3 : (S.card * 2 - Fintype.card X : ℝ) ≤ k - 1 := by linarith
            have := mul_le_mul_of_nonneg_right h3 hγ
            linarith
  · obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset X))
      (n := k - 1) (by rw [Finset.card_univ]; omega)
    have hD : (insert none (T.image some)).Nonempty := Finset.insert_nonempty _ _
    refine le_trans ?_ (sum_sup'_le_messageValue p E u _ hD ?_)
    · calc ∑ x, b x + ((k : ℝ) - 1) * γ = ∑ x, (b x + if x ∈ T then γ else 0) := by
            simp [Finset.sum_add_distrib, hT, Nat.cast_sub (Nat.succ_le_of_lt hk)]
        _ ≤ _ := by
            refine Finset.sum_le_sum fun x _ ↦ ?_
            split_ifs with hx
            · rw [← hright]
              exact Finset.le_sup' _
                (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hx))
            · rw [add_zero, ← hnone]
              exact Finset.le_sup' _ (Finset.mem_insert_self _ _)
    · refine (Finset.card_insert_le _ _).trans ?_
      have := Finset.card_image_le (s := T) (f := some)
      omega

theorem experimentValue_eq_of_bets (hγ : 0 ≤ γ) (hnone : ∀ x, signalPayoff p E u x none = b x)
    (hright : ∀ x, signalPayoff p E u x (some x) = b x + γ)
    (hwrong : ∀ x i, i ≠ x → signalPayoff p E u x (some i) ≤ b x - γ) :
    experimentValue p E u = ∑ x, b x + Fintype.card X * γ := by
  have h (x : X) : Finset.univ.sup' ⟨Classical.arbitrary (Option X), Finset.mem_univ _⟩
      (signalPayoff p E u x) = b x + γ := by
    refine le_antisymm (Finset.sup'_le _ _ fun a _ ↦ ?_) ?_
    · cases a with
      | none => rw [hnone]; linarith
      | some i =>
        by_cases hi : i = x
        · rw [hi, hright]
        · have := hwrong x i hi
          linarith
    · rw [← hright]
      exact Finset.le_sup' _ (Finset.mem_univ (some x))
  simp [experimentValue, h, Finset.sum_add_distrib]

theorem priorValue_eq_of_bets (hγ : 0 ≤ γ) (hnone : ∀ x, signalPayoff p E u x none = b x)
    (hright : ∀ x, signalPayoff p E u x (some x) = b x + γ)
    (hwrong : ∀ x i, i ≠ x → signalPayoff p E u x (some i) ≤ b x - γ)
    (hm : 1 < Fintype.card X) :
    priorValue p u = ∑ x, b x := by
  rw [← messageValue_one p E, messageValue_eq_of_bets p E u hγ hnone hright hwrong one_pos hm]
  simp

end BetOrPass

section Exact

variable {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

theorem signalPayoff_full {A : Type*} (p : Θ → ℝ) (u : Θ → A → ℝ) (x : Θ) (a : A) :
    signalPayoff p (FiniteExperiment.full Θ) u x a = p x * u x a := by
  simp [signalPayoff, FiniteExperiment.full]

/-- Bet on a state or pass. Passing pays `0`; a bet wins `1 / p θ` in the state it names and
loses `1 / p θ` in every other state `θ`. -/
noncomputable def betOrPass (p : Θ → ℝ) (θ : Θ) : Option Θ → ℝ
  | none => 0
  | some j => (if j = θ then 1 else -1) / p θ

/-- Name the state: a correct name pays `1 / p θ`, a wrong one nothing. -/
noncomputable def nameState (p : Θ → ℝ) (θ j : Θ) : ℝ :=
  (if j = θ then 1 else 0) / p θ

variable {p : Θ → ℝ} (hp : ∀ θ, 0 < p θ)

theorem signalPayoff_betOrPass_none (x : Θ) :
    signalPayoff p (FiniteExperiment.full Θ) (betOrPass p) x none = 0 := by
  rw [signalPayoff_full, betOrPass, mul_zero]

include hp

theorem signalPayoff_betOrPass_some (x j : Θ) :
    signalPayoff p (FiniteExperiment.full Θ) (betOrPass p) x (some j) =
      if j = x then 1 else -1 := by
  rw [signalPayoff_full, betOrPass, mul_div_cancel₀ _ (hp x).ne']

theorem experimentValue_betOrPass :
    experimentValue p (FiniteExperiment.full Θ) (betOrPass p) = Fintype.card Θ := by
  rw [experimentValue_eq_of_bets p _ _ (b := 0) zero_le_one signalPayoff_betOrPass_none
    (fun x ↦ by simp [signalPayoff_betOrPass_some hp])
    fun x i hi ↦ by simp [signalPayoff_betOrPass_some hp, hi]]
  simp

/-- `k` messages about more than `k` states are worth `k - 1` bets. -/
theorem messageValue_betOrPass {k : ℕ} (hk : 0 < k) (hkn : k < Fintype.card Θ) :
    messageValue p (FiniteExperiment.full Θ) (betOrPass p) k = (k : ℝ) - 1 := by
  rw [messageValue_eq_of_bets p _ _ (b := 0) zero_le_one signalPayoff_betOrPass_none
    (fun x ↦ by simp [signalPayoff_betOrPass_some hp])
    (fun x i hi ↦ by simp [signalPayoff_betOrPass_some hp, hi]) hk hkn]
  simp

theorem priorValue_betOrPass (hn : 1 < Fintype.card Θ) : priorValue p (betOrPass p) = 0 := by
  rw [← messageValue_one p (FiniteExperiment.full Θ), messageValue_betOrPass hp one_pos hn]
  simp

end Exact

universe v

/-- **The exact share of the value of information kept by `k` messages.** For every prior that
gives all `n` states positive probability, `(k - 1) / n` is the largest constant `c` such that
in every decision problem `k` messages keep the fraction `c` of the gain from learning the
state. This holds for all `1 ≤ k < n`; at `k = n` the share jumps to `1`
(`messageValue_card`). -/
theorem isGreatest_share {Θ : Type v} [Fintype Θ] [DecidableEq Θ] {p : Θ → ℝ}
    (hp : ∀ θ, 0 < p θ) {k : ℕ} (hk : 0 < k) (hkn : k < Fintype.card Θ) :
    IsGreatest {c : ℝ | ∀ (A : Type v) [Fintype A] [Nonempty A] (u : Θ → A → ℝ),
      c * (experimentValue p (FiniteExperiment.full Θ) u - priorValue p u) ≤
        messageValue p (FiniteExperiment.full Θ) u k - priorValue p u}
      (((k : ℝ) - 1) / Fintype.card Θ) := by
  refine ⟨fun A _ _ u ↦ share_mul_gain_le_messageValue_sub p _ u hk hkn.le, fun c hc ↦ ?_⟩
  have h := hc (Option Θ) (betOrPass p)
  rw [experimentValue_betOrPass hp, messageValue_betOrPass hp hk hkn,
    priorValue_betOrPass hp (lt_of_le_of_lt hk hkn), sub_zero, sub_zero] at h
  have hn : (0 : ℝ) < Fintype.card Θ := by
    exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) hkn
  exact (le_div_iff₀ hn).2 h

theorem signalPayoff_nameState {Θ : Type*} [Fintype Θ] [DecidableEq Θ] {p : Θ → ℝ}
    (hp : ∀ θ, 0 < p θ) (x j : Θ) :
    signalPayoff p (FiniteExperiment.full Θ) (nameState p) x j = if j = x then 1 else 0 := by
  rw [signalPayoff_full, nameState, mul_div_cancel₀ _ (hp x).ne']

/-- **The exact share for nonnegative payoffs** is `k / n`: naming the state is the worst case. -/
theorem isGreatest_share_of_nonneg {Θ : Type v} [Fintype Θ] [DecidableEq Θ] {p : Θ → ℝ}
    (hp : ∀ θ, 0 < p θ) {k : ℕ} (hk : 0 < k) (hkn : k ≤ Fintype.card Θ) :
    IsGreatest {c : ℝ | ∀ (A : Type v) [Fintype A] [Nonempty A] (u : Θ → A → ℝ),
      (∀ θ a, 0 ≤ u θ a) →
      c * experimentValue p (FiniteExperiment.full Θ) u ≤
        messageValue p (FiniteExperiment.full Θ) u k}
      ((k : ℝ) / Fintype.card Θ) := by
  refine ⟨fun A _ _ u hu ↦
    share_mul_experimentValue_le_messageValue p _ u (fun θ ↦ (hp θ).le) hu hk hkn,
    fun c hc ↦ ?_⟩
  have hn : 0 < Fintype.card Θ := hk.trans_le hkn
  have : Nonempty Θ := Fintype.card_pos_iff.1 hn
  have h := hc Θ (nameState p) fun θ j ↦
    div_nonneg (by split_ifs <;> norm_num) (hp θ).le
  have hfull : experimentValue p (FiniteExperiment.full Θ) (nameState p) = Fintype.card Θ := by
    have h (x : Θ) : Finset.univ.sup' ⟨Classical.arbitrary Θ, Finset.mem_univ _⟩
        (signalPayoff p (FiniteExperiment.full Θ) (nameState p) x) = 1 := by
      refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) ?_
      · rw [signalPayoff_nameState hp]; split_ifs <;> norm_num
      · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ x))
        rw [signalPayoff_nameState hp, ite_eq_left rfl]
    simp [experimentValue, h]
  have hk' : messageValue p (FiniteExperiment.full Θ) (nameState p) k ≤ k := by
    refine messageValue_le_of_menu p _ _ hk fun D hD hcard ↦ ?_
    calc ∑ x, D.sup' hD (signalPayoff p (FiniteExperiment.full Θ) (nameState p) x)
        ≤ ∑ x, if x ∈ D then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun x _ ↦ Finset.sup'_le _ _ fun j hj ↦ ?_
          rw [signalPayoff_nameState hp]
          by_cases hjx : j = x
          · subst hjx; simp [hj]
          · rw [ite_eq_right hjx]; split_ifs <;> norm_num
      _ = D.card := by simp
      _ ≤ k := by exact_mod_cast hcard
  rw [hfull] at h
  exact (le_div_iff₀ (by exact_mod_cast hn)).2 (h.trans hk')

end MathEconLib.Decision
