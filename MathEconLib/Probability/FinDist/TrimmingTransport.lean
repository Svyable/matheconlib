/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.TrimmingInterval
public import MathEconLib.Probability.FinDist.Map
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stability of trimmed totals under finite transport

A partial weight can be pushed along a map or lifted proportionately within
each fiber. Zero-mass fibers have no selected mass. Thus trimming commutes
with pushforward on a finite outcome space. A coupling then bounds changes
in either trimmed endpoint by its expected absolute payoff discrepancy,
and in a trimmed mean by that discrepancy divided by the retained mass.

The finite selection interval is the shared theorem of Sven Hardy Benson
and Tetsuya Kaji in #1612. This module extends it without imposing an order
on labels or requiring nonnegative payoffs. It does not define a competing
transport distance: any coupling, including an optimal one, can be used.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace MathEconLib.Probability.FinDist

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

section Pushforward

variable [DecidableEq β] (d : FinDist α) (φ : α → β)

/-- Sum selected weights in each fiber of the observation map. -/
def pushPartial (w : α → ℝ) (b : β) : ℝ := ∑ a with φ a = b, w a

theorem sum_pushPartial_mul (w : α → ℝ) (f : β → ℝ) :
    ∑ b, pushPartial φ w b * f b = ∑ a, w a * f (φ a) := by
  simp only [pushPartial, Finset.sum_mul, Finset.sum_filter, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => by simp

theorem sum_pushPartial (w : α → ℝ) :
    ∑ b, pushPartial φ w b = ∑ a, w a := by
  simpa only [mul_one] using sum_pushPartial_mul φ w (fun _ => 1)

theorem pushPartial_mem {p : ℝ} {w : α → ℝ} (hw : w ∈ d.partialWeights p) :
    pushPartial φ w ∈ (d.map φ).partialWeights p := by
  obtain ⟨h0, hd, hs⟩ := hw
  refine ⟨fun b => Finset.sum_nonneg fun a _ => h0 a, fun b => ?_, ?_⟩
  · rw [FinDist.pmf_eq_coe, map_apply]
    exact Finset.sum_le_sum fun a _ => hd a
  · rw [sum_pushPartial, hs]

/-- Lift the selected fraction of a fiber to every outcome in that fiber.
At a zero-mass fiber the ratio is zero by totalized division, and the
partial weight there is necessarily zero. -/
def liftPartial (w : β → ℝ) (a : α) : ℝ :=
  d.pmf a * (w (φ a) / (d.map φ).pmf (φ a))

theorem push_liftPartial {p : ℝ} {w : β → ℝ} (hw : w ∈ (d.map φ).partialWeights p) :
    pushPartial φ (liftPartial d φ w) = w := by
  funext b
  obtain ⟨h0, hd, _⟩ := hw
  unfold pushPartial liftPartial
  calc
    _ = ∑ a with φ a = b, d.pmf a * (w b / (d.map φ).pmf b) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [(Finset.mem_filter.mp ha).2]
    _ = (d.map φ).pmf b * (w b / (d.map φ).pmf b) := by
      rw [← Finset.sum_mul, FinDist.pmf_eq_coe, map_apply]
      simp only [FinDist.pmf_eq_coe]
    _ = w b := by
      by_cases hz : (d.map φ).pmf b = 0
      · have hwz : w b = 0 := le_antisymm (hd b |>.trans_eq hz) (h0 b)
        rw [hz, zero_mul, hwz]
      · rw [mul_comm, div_mul_cancel₀ _ hz]

theorem liftPartial_mem {p : ℝ} {w : β → ℝ} (hw : w ∈ (d.map φ).partialWeights p) :
    liftPartial d φ w ∈ d.partialWeights p := by
  obtain ⟨h0, hd, hs⟩ := hw
  refine ⟨fun a => mul_nonneg (d.nonneg a)
    (div_nonneg (h0 (φ a)) ((d.map φ).nonneg _)), fun a => ?_, ?_⟩
  · unfold liftPartial
    apply mul_le_of_le_one_right (d.nonneg a)
    by_cases hz : (d.map φ).pmf (φ a) = 0
    · rw [hz, div_zero]
      norm_num
    · exact (div_le_one (lt_of_le_of_ne ((d.map φ).nonneg _) (Ne.symm hz))).2 (hd _)
  · rw [← sum_pushPartial φ, push_liftPartial d φ ⟨h0, hd, hs⟩, hs]

/-- Trimming the pushforward law or trimming the lifted payoff has the same
attained bottom mass. -/
theorem bottomMass_map_eq (f : β → ℝ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (d.map φ).bottomMass f p = d.bottomMass (f ∘ φ) p := by
  obtain ⟨u, hu, eu⟩ := d.exists_mem_partialWeights_bottomMass_eq (f ∘ φ) hp
  obtain ⟨w, hw, ew⟩ := (d.map φ).exists_mem_partialWeights_bottomMass_eq f hp
  apply le_antisymm
  · calc
      _ ≤ ∑ b, pushPartial φ u b * f b := (d.map φ).bottomMass_le f (pushPartial_mem d φ hu)
      _ = _ := (sum_pushPartial_mul φ u f).trans eu.symm
  · calc
      _ ≤ ∑ a, liftPartial d φ w a * (f ∘ φ) a :=
        d.bottomMass_le (f ∘ φ) (liftPartial_mem d φ hw)
      _ = ∑ b, pushPartial φ (liftPartial d φ w) b * f b :=
        (sum_pushPartial_mul φ _ f).symm
      _ = _ := by rw [push_liftPartial d φ hw, ← ew]

end Pushforward

section PayoffChange

variable (d : FinDist α) (f g : α → ℝ)

private theorem partial_payoff_le {p : ℝ} {w : α → ℝ} (hw : w ∈ d.partialWeights p) :
    ∑ a, w a * f a ≤ ∑ a, w a * g a + d.expect (fun a => |f a - g a|) := by
  obtain ⟨h0, hd, _⟩ := hw
  rw [expect_eq_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  simp only [smul_eq_mul]
  have h₁ := mul_le_mul_of_nonneg_left (le_abs_self (f a - g a)) (h0 a)
  have h₂ := mul_le_mul_of_nonneg_right (hd a) (abs_nonneg (f a - g a))
  linarith [h₁.trans h₂]

/-- A bottom mass changes by at most the expected absolute payoff change. -/
theorem abs_sub_bottomMass_le {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    |d.bottomMass f p - d.bottomMass g p| ≤ d.expect (fun a => |f a - g a|) := by
  obtain ⟨u, hu, eu⟩ := d.exists_mem_partialWeights_bottomMass_eq f hp
  obtain ⟨w, hw, ew⟩ := d.exists_mem_partialWeights_bottomMass_eq g hp
  have h₁ := (d.bottomMass_le f hw).trans (partial_payoff_le d f g hw)
  rw [← ew] at h₁
  have h₂ := (d.bottomMass_le g hu).trans (partial_payoff_le d g f hu)
  rw [← eu] at h₂
  have hswap : d.expect (fun a => |g a - f a|) = d.expect (fun a => |f a - g a|) :=
    congrArg d.expect (funext fun a => abs_sub_comm _ _)
  rw [hswap] at h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The upper endpoint of the selection interval, using the existing
complement formula rather than a new trimmed-statistic representation. -/
theorem exists_topPartial {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∃ w ∈ d.partialWeights p, ∑ a, w a * f a = d.expect f - d.bottomMass f (1 - p) := by
  have he := d.image_partialWeights f hp
  obtain ⟨u, hu, eu⟩ := d.exists_mem_partialWeights_bottomMass_eq f hp
  have h := (show d.bottomMass f p ∈ (fun w => ∑ a, w a * f a) '' d.partialWeights p
    from ⟨u, hu, eu.symm⟩)
  rw [he] at h
  have hm : d.expect f - d.bottomMass f (1 - p) ∈
      (fun w => ∑ a, w a * f a) '' d.partialWeights p := by
    rw [he]
    exact ⟨h.2, le_rfl⟩
  exact hm

/-- The upper endpoint changes by the same bound, not twice the bound from
separately perturbing its mean and its complementary bottom mass. -/
theorem abs_sub_topMass_le {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    |(d.expect f - d.bottomMass f (1 - p)) - (d.expect g - d.bottomMass g (1 - p))| ≤
      d.expect (fun a => |f a - g a|) := by
  obtain ⟨u, hu, eu⟩ := exists_topPartial d f hp
  obtain ⟨w, hw, ew⟩ := exists_topPartial d g hp
  have hf := (show (∑ a, w a * f a) ∈
      (fun w => ∑ a, w a * f a) '' d.partialWeights p from ⟨w, hw, rfl⟩)
  have hg := (show (∑ a, u a * g a) ∈
      (fun w => ∑ a, w a * g a) '' d.partialWeights p from ⟨u, hu, rfl⟩)
  rw [d.image_partialWeights f hp] at hf
  rw [d.image_partialWeights g hp] at hg
  have h₁ := (partial_payoff_le d f g hu).trans
    (add_le_add hg.2 le_rfl)
  have h₂ := (partial_payoff_le d g f hw).trans
    (add_le_add hf.2 le_rfl)
  rw [eu] at h₁
  rw [ew] at h₂
  have hswap : d.expect (fun a => |g a - f a|) = d.expect (fun a => |f a - g a|) :=
    congrArg d.expect (funext fun a => abs_sub_comm _ _)
  rw [hswap] at h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end PayoffChange

/-- Any joint law with the specified marginal observations bounds both
endpoints of the trimmed totals. -/
theorem trimming_transport [DecidableEq β] [DecidableEq γ] (J : FinDist α)
    (φ : α → β) (ψ : α → γ) (f : β → ℝ) (g : γ → ℝ)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    |(J.map φ).bottomMass f p - (J.map ψ).bottomMass g p| ≤
        J.expect (fun a => |f (φ a) - g (ψ a)|) ∧
    |((J.map φ).expect f - (J.map φ).bottomMass f (1 - p)) -
        ((J.map ψ).expect g - (J.map ψ).bottomMass g (1 - p))| ≤
          J.expect (fun a => |f (φ a) - g (ψ a)|) := by
  constructor
  · rw [bottomMass_map_eq J φ f hp, bottomMass_map_eq J ψ g hp]
    exact abs_sub_bottomMass_le J (f ∘ φ) (g ∘ ψ) hp
  · have hp' : 1 - p ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr hp.2, by linarith [hp.1]⟩
    rw [expect_map, expect_map, bottomMass_map_eq J φ f hp', bottomMass_map_eq J ψ g hp']
    exact abs_sub_topMass_le J (f ∘ φ) (g ∘ ψ) hp

/-- Dividing by the retained positive mass gives the corresponding endpoint
bounds for trimmed means. -/
theorem trimmed_means_transport [DecidableEq β] [DecidableEq γ] (J : FinDist α)
    (φ : α → β) (ψ : α → γ) (f : β → ℝ) (g : γ → ℝ)
    {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) :
    |(J.map φ).bottomMass f p / p - (J.map ψ).bottomMass g p / p| ≤
        J.expect (fun a => |f (φ a) - g (ψ a)|) / p ∧
    |((J.map φ).expect f - (J.map φ).bottomMass f (1 - p)) / p -
        ((J.map ψ).expect g - (J.map ψ).bottomMass g (1 - p)) / p| ≤
          J.expect (fun a => |f (φ a) - g (ψ a)|) / p := by
  obtain ⟨hl, hu⟩ := trimming_transport J φ ψ f g ⟨hp.1.le, hp.2⟩
  constructor
  · rw [← sub_div, abs_div, abs_of_pos hp.1]
    exact div_le_div_of_nonneg_right hl hp.1.le
  · rw [← sub_div, abs_div, abs_of_pos hp.1]
    exact div_le_div_of_nonneg_right hu hp.1.le

end MathEconLib.Probability.FinDist
