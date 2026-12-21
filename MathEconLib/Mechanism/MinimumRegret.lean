/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Mechanism.CyclicMonotonicity
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Minimum regret of an outcome rule

Charge payments to agents. An arrow from report s to true type t records the gross
utility lost by that deviation. Allowing ε regret adds ε to every arrow cost.
Repeated vertices split a closed walk into shorter cycles, so on finite report spaces
a single simple cycle certifies the least feasible regret, including at zero.

This extends the library's formalization of Rochet (1987) by Arthur Freitas Ramos,
David Barros Hulak and Ruy Jose Guerra Barretto de Queiroz. The optimization is the
minimum cycle mean problem of Karp (1978), with sign reversed.
-/

@[expose] public section

namespace MathEconLib.Mechanism.DirectMechanism.Quasilinear

open Quiver.Complete

variable {T O : Type*}

/-- No report improves utility by more than ε, with positive payments charged to the agent. -/
def RegretAtMost (v : T → O → ℝ) (f : T → O) (p : T → ℝ) (ε : ℝ) : Prop :=
  ∀ t s, v t (f s) - p s ≤ v t (f t) - p t + ε

/-- The average gross gain from reporting the preceding vertex of a cycle.
An empty interior represents the single truthful self-loop. -/
noncomputable def cycleRegret (v : T → O → ℝ) (f : T → O) (a : T) (l : List T) : ℝ :=
  -(path a l a).addWeight (weight (misreportLoss v f)) / (l.length + 1 : ℝ)

private theorem split_cost (w : T → T → ℝ) (a b c : T) (l r : List T) :
    (path a (l ++ b :: r) c).addWeight (weight w) =
      (path a l b).addWeight (weight w) + (path b r c).addWeight (weight w) := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih => simp [ih, add_assoc]

private theorem repeated {l : List T} (h : ¬ l.Nodup) :
    ∃ b : T, ∃ u v r : List T, l = u ++ b :: (v ++ b :: r) := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hx : x ∈ xs
    · obtain ⟨v, r, hr⟩ := List.append_of_mem hx
      exact ⟨x, [], v, r, by simp [hr]⟩
    · obtain ⟨b, u, v, r, hr⟩ := ih fun hn => h (List.nodup_cons.mpr ⟨hx, hn⟩)
      exact ⟨b, x :: u, v, r, by simp [hr]⟩

private theorem all_cycles (w : T → T → ℝ)
    (h : ∀ a l, (a :: l).Nodup → 0 ≤ (path a l a).addWeight (weight w))
    (a : T) (l : List T) : 0 ≤ (path a l a).addWeight (weight w) := by
  suffices aux : ∀ n : ℕ, ∀ b : T, ∀ r : List T, r.length ≤ n →
      0 ≤ (path b r b).addWeight (weight w) from aux l.length a l le_rfl
  intro n
  induction n with
  | zero =>
    intro b r hr
    have : r = [] := List.length_eq_zero_iff.mp (by omega)
    subst r
    exact h b [] (by simp)
  | succ n ih =>
    intro b r hr
    by_cases hb : b ∈ r
    · obtain ⟨u, v, rfl⟩ := List.append_of_mem hb
      simp only [List.length_append, List.length_cons] at hr
      rw [split_cost]
      exact add_nonneg (ih b u (by omega)) (ih b v (by omega))
    by_cases hl : r.Nodup
    · exact h b r (List.nodup_cons.mpr ⟨hb, hl⟩)
    obtain ⟨c, u, v, z, rfl⟩ := repeated hl
    simp only [List.length_append, List.length_cons] at hr
    have h₁ := ih c v (by omega)
    have h₂ := ih b (u ++ c :: z) (by
      simp only [List.length_append, List.length_cons]
      omega)
    rw [split_cost] at h₂
    rw [split_cost, split_cost]
    linarith

private theorem path_list (w : T → T → ℝ) {a b : Quiver.Complete T}
    (q : Quiver.Path a b) :
    q.addWeight (weight w) = 0 ∧ a = b ∨
      ∃ l, q.addWeight (weight w) = (path a.as l b.as).addWeight (weight w) := by
  induction q with
  | nil => exact Or.inl ⟨by simp, rfl⟩
  | @cons b c q e ih =>
    right
    rw [Quiver.Path.addWeight_cons, weight_apply]
    rcases ih with ⟨hz, rfl⟩ | ⟨l, hl⟩
    · exact ⟨[], by simp [hz]⟩
    · exact ⟨l ++ [b.as], by rw [split_cost, addWeight_path_nil, hl]⟩

private theorem shifted_cost (w : T → T → ℝ) (ε : ℝ) (a b : T) (l : List T) :
    (path a l b).addWeight (weight fun i j => w i j + ε) =
      (path a l b).addWeight (weight w) + (l.length + 1 : ℝ) * ε := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [addWeight_path_cons, addWeight_path_cons, ih, List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

/-- On arbitrary report spaces it suffices to check all finite simple cycles. -/
theorem exists_payment_regretAtMost_iff (v : T → O → ℝ) (f : T → O) (ε : ℝ) :
    (∃ p, RegretAtMost v f p ε) ↔
      ∀ a l, (a :: l).Nodup → cycleRegret v f a l ≤ ε := by
  let w := fun s t => misreportLoss v f s t + ε
  have hc (a : T) (l : List T) : cycleRegret v f a l ≤ ε ↔
      0 ≤ (path a l a).addWeight (weight w) := by
    unfold cycleRegret w
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < l.length + 1), shifted_cost]
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨p, hp⟩ a l _
    apply (hc a l).2
    have hh : Quiver.HasNoNegativeCycle (weight w) := by
      apply Quiver.hasNoNegativeCycle_of_potential (φ := fun t => p t.as)
      intro s t e
      rw [weight_apply]
      unfold w misreportLoss
      linarith [hp t.as s.as]
    exact hh _
  · intro h
    have hh : Quiver.HasNoNegativeCycle (weight w) := by
      intro a q
      rcases path_list w q with ⟨hz, _⟩ | ⟨l, hl⟩
      · exact hz.ge
      rw [hl]
      exact all_cycles w (fun b r hr => (hc b r).1 (h b r hr)) a.as l
    obtain ⟨p, hp⟩ := (Quiver.hasNoNegativeCycle_iff_exists_potential
      Quiver.Complete.isStronglyConnected).1 hh
    refine ⟨fun t => p ⟨t⟩, fun t s => ?_⟩
    have hst := hp (s := ⟨s⟩) (t := ⟨t⟩) ()
    change p ⟨t⟩ - p ⟨s⟩ ≤ v t (f t) - v t (f s) + ε at hst
    linarith

/-- The least achievable tolerance is attained by anchored payments and certified
by a simple cycle. Any smaller tolerance fails for every payment rule. -/
theorem minimumRegret [Finite T] (v : T → O → ℝ) (f : T → O) (anchor : T) :
    ∃ a l, (a :: l).Nodup ∧
      IsLeast {ε | ∃ p, p anchor = 0 ∧ RegretAtMost v f p ε} (cycleRegret v f a l) ∧
      IsGreatest {r | ∃ b k, r = cycleRegret v f b k} (cycleRegret v f a l) := by
  classical
  let _ := Fintype.ofFinite T
  let S : Finset (T × {l : List T // l.Nodup}) :=
    Finset.univ.filter fun x => x.1 ∉ x.2.val
  have hs : S.Nonempty := ⟨(anchor, ⟨[], by simp⟩), by simp [S]⟩
  let g := fun x : T × {l : List T // l.Nodup} => cycleRegret v f x.1 x.2.val
  obtain ⟨⟨a, l, hl⟩, ha, hmax⟩ := S.exists_max_image g hs
  have hn : (a :: l).Nodup := List.nodup_cons.mpr ⟨(Finset.mem_filter.mp ha).2, hl⟩
  obtain ⟨p, hp⟩ := (exists_payment_regretAtMost_iff v f (cycleRegret v f a l)).2
    fun b k hk => hmax (b, ⟨k, (List.nodup_cons.mp hk).2⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (List.nodup_cons.mp hk).1⟩)
  refine ⟨a, l, hn, ⟨⟨fun t => p t - p anchor, sub_self _, fun t s => ?_⟩, ?_⟩,
    ⟨⟨a, l, rfl⟩, ?_⟩⟩
  · linarith [hp t s]
  · rintro ε ⟨q, _, hq⟩
    exact (exists_payment_regretAtMost_iff v f ε).1 ⟨q, hq⟩ a l hn
  · rintro _ ⟨b, k, rfl⟩
    let ε := cycleRegret v f a l
    let w := fun s t => misreportLoss v f s t + ε
    have hh : Quiver.HasNoNegativeCycle (weight w) := by
      apply Quiver.hasNoNegativeCycle_of_potential (φ := fun t => p t.as)
      intro s t e
      rw [weight_apply]
      unfold w misreportLoss ε
      linarith [hp t.as s.as]
    have hz := hh (path b k b)
    unfold w at hz
    rw [shifted_cost] at hz
    unfold cycleRegret
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < k.length + 1)]
    change _ ≤ ε * _
    linarith

end MathEconLib.Mechanism.DirectMechanism.Quasilinear
