/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Econometrics.FiniteMomentBounds
public import MathEconLibExamples.Econometrics.BoundedExclusion
public import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Binary instrumental variables with defiers and direct effects

A randomized binary instrument selects one of two columns of a single population of
response types. Treatment and outcome are binary. Each arm's law of (D,Y) is specified
by its treatment probability and the masses of treated and untreated successes.

The target is E[Y(1,0) - Y(0,0) | D(0)=0, D(1)=1], holding the instrument at zero.
The defier cap and the direct-effect cap constrain the same population. Two versions
are provided. The share cap bounds the fraction changing outcome at either fixed
treatment. The mean cap bounds the absolute signed mean of
Y(D(1),1) - Y(D(1),0), allowing cancellation. They need not agree.

* `identified_eq_interval` gives the exact finite formula, including the empty set.
* `sharp` gives a finite construction of both endpoint laws for any compatible table
  admitting positive complier mass, including a zero first stage.
  `feasible_iff` also detects incompatible tables.
* `outer` gives simple algebraic bounds, with exact attainment on a region of tables
  in the companion application. The complier denominator changes with the defier mass.

## References

Guido W. Imbens and Joshua D. Angrist (1994), *Identification and Estimation of Local
Average Treatment Effects*, Econometrica 62(2), 467–475. https://doi.org/10.2307/2951620
The benchmark in Theorem 1 has exclusion and monotonicity. We allow both to fail.
Claudia Noack (2021), *Sensitivity of LATE Estimates to Violations of the Monotonicity
Assumption*, https://arxiv.org/abs/2106.06421. We use a defier share cap with a different
second restriction and do not formalize that paper's sensitivity model.
-/

@[expose] public section

open MathEconLib.Probability
open MathEconLib.Examples.Econometrics.MomentBounds

namespace MathEconLib.Examples.Econometrics.JointIV

noncomputable section

/-- One of the 64 deterministic profiles. Outcome subscripts are (treatment, instrument). -/
structure Response where
  /-- Treatment at instrument zero. -/
  d0 : Bool
  /-- Treatment at instrument one. -/
  d1 : Bool
  /-- Untreated outcome at instrument zero. -/
  y00 : Bool
  /-- Untreated outcome at instrument one. -/
  y01 : Bool
  /-- Treated outcome at instrument zero. -/
  y10 : Bool
  /-- Treated outcome at instrument one. -/
  y11 : Bool
  deriving DecidableEq, Fintype

/-- Six observable coordinates. The two arm tables, in the order
(treated success, treated failure, untreated success, untreated failure), are
(a, p-a, b+w, 1-p-b-w) and (a+v, p+s-a-v, b, 1-p-s-b). -/
structure Table where
  /-- Treatment probability in arm zero. -/
  p : ℝ
  /-- First stage. -/
  s : ℝ
  /-- Treated success mass in arm zero. -/
  a : ℝ
  /-- Increase in treated success mass. -/
  v : ℝ
  /-- Untreated success mass in arm one. -/
  b : ℝ
  /-- Decrease in untreated success mass. -/
  w : ℝ

/-- Two alternatives for bounding departures from exclusion. -/
inductive Cap
  | share
  | mean

/-- Indicator in the real numbers. -/
def bit (b : Bool) : ℝ := if b then 1 else 0

/-- Complier indicator. -/
def complier (x : Response) : ℝ := bit (!x.d0 && x.d1)

/-- Defier indicator. -/
def defier (x : Response) : ℝ := bit (x.d0 && !x.d1)

/-- Treatment gain under the baseline instrument, weighted by complier membership. -/
def gain (x : Response) : ℝ := complier x * (bit x.y10 - bit x.y00)

/-- Any violation of exclusion, counting a unit at most once. -/
def affected (x : Response) : ℝ := bit ((x.y00 != x.y01) || (x.y10 != x.y11))

/-- Signed outcome change holding treatment fixed at D(1). -/
def direct (x : Response) : ℝ :=
  if x.d1 then bit x.y11 - bit x.y10 else bit x.y01 - bit x.y00

/-- Observed treated successes in arm zero. -/
def t0 (x : Response) : ℝ := bit (x.d0 && x.y10)

/-- Observed treated successes in arm one. -/
def t1 (x : Response) : ℝ := bit (x.d1 && x.y11)

/-- Observed untreated successes in arm zero. -/
def u0 (x : Response) : ℝ := bit (!x.d0 && x.y00)

/-- Observed untreated successes in arm one. -/
def u1 (x : Response) : ℝ := bit (!x.d1 && x.y01)

/-- The observed table and both sensitivity restrictions hold simultaneously. -/
def Fits (T : Table) (F δ : ℝ) (k : Cap) (μ : FinDist Response) : Prop :=
  μ.expect (fun x ↦ bit x.d0) = T.p ∧ μ.expect (fun x ↦ bit x.d1) = T.p + T.s ∧
  μ.expect t0 = T.a ∧ μ.expect t1 = T.a + T.v ∧
  μ.expect u0 = T.b + T.w ∧ μ.expect u1 = T.b ∧
  μ.expect defier ≤ F ∧
  match k with
  | .share => μ.expect affected ≤ δ
  | .mean => |μ.expect direct| ≤ δ

/-- Set of conditional average gains consistent with the complete table. -/
def identified (T : Table) (F δ : ℝ) (k : Cap) : Set ℝ :=
  {r | ∃ μ, Fits T F δ k μ ∧ 0 < μ.expect complier ∧ μ.expect gain / μ.expect complier = r}

/-- Nonnegative mean of this row imposes an upper bound. -/
def upper (f : Response → ℝ) (c : ℝ) := fun x ↦ c - f x

/-- Nonnegative mean of this row imposes a lower bound. -/
def lower (f : Response → ℝ) (c : ℝ) := fun x ↦ f x - c

/-- Two opposite moment inequalities encode an equality. -/
def atMean (f : Response → ℝ) (c : ℝ) := [upper f c, lower f c]

/-- Moment rows to impose on the finite population. Each equality uses two half-spaces. -/
def restrictions (T : Table) (F δ : ℝ) (k : Cap) : List (Response → ℝ) :=
  (match k with
    | .share => [upper affected δ]
    | .mean => [lower direct (-δ), upper direct δ]) ++
  [upper defier F] ++ atMean u1 T.b ++ atMean u0 (T.b + T.w) ++
  atMean t1 (T.a + T.v) ++ atMean t0 T.a ++
  atMean (fun x ↦ bit x.d1) (T.p + T.s) ++ atMean (fun x ↦ bit x.d0) T.p

variable {T : Table} {F δ : ℝ} {k : Cap} {μ : FinDist Response}

private theorem expect_sub (μ : FinDist Response) (f g : Response → ℝ) :
    μ.expect (fun x ↦ f x - g x) = μ.expect f - μ.expect g := by
  simp only [FinDist.expect_eq_sum, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]

private theorem upper_iff (μ : FinDist Response) (f : Response → ℝ) (c : ℝ) :
    0 ≤ μ.expect (upper f c) ↔ μ.expect f ≤ c := by
  unfold upper
  rw [expect_sub μ (fun _ ↦ c) f, FinDist.expect_const, sub_nonneg]

private theorem lower_iff (μ : FinDist Response) (f : Response → ℝ) (c : ℝ) :
    0 ≤ μ.expect (lower f c) ↔ c ≤ μ.expect f := by
  unfold lower
  rw [expect_sub μ f (fun _ ↦ c), FinDist.expect_const, sub_nonneg]

theorem meets_iff : Meets (restrictions T F δ k) μ ↔ Fits T F δ k μ := by
  cases k <;>
    simp only [Meets, restrictions, List.forall_mem_append, atMean, List.forall_mem_cons,
      List.not_mem_nil, false_implies, forall_const, and_true, upper_iff, lower_iff,
      le_antisymm_iff.symm, Fits, abs_le] <;> tauto

/-- The first stage is the difference between the two switcher shares. -/
theorem complier_mass (h : Fits T F δ k μ) : μ.expect complier = T.s + μ.expect defier := by
  have he : (fun x ↦ complier x - defier x) =
      (fun x : Response ↦ bit x.d1 - bit x.d0) := by
    funext x
    cases h0 : x.d0 <;> cases h1 : x.d1 <;> norm_num [bit, complier, defier, h0, h1]
  have hx := congrArg μ.expect he
  rw [expect_sub, expect_sub μ (fun x ↦ bit x.d1) (fun x ↦ bit x.d0), h.1, h.2.1] at hx
  linarith

theorem complier_pos (hs : 0 < T.s) (h : Fits T F δ k μ) : 0 < μ.expect complier := by
  rw [complier_mass h]
  exact add_pos_of_pos_of_nonneg hs (μ.expect_nonneg _ fun x ↦ by
    unfold defier bit
    split <;> norm_num)

theorem feasible_iff : (∃ μ, Fits T F δ k μ) ↔ (candidates (restrictions T F δ k)).Nonempty := by
  simp only [candidates_nonempty_iff, meets_iff]

private theorem identified_eq :
    identified T F δ k = ratios (restrictions T F δ k) gain complier := by
  simp only [identified, ratios, meets_iff]

private theorem abs_mean_le {f g : Response → ℝ} (μ : FinDist Response)
    (h : ∀ x, |f x| ≤ g x) : |μ.expect f| ≤ μ.expect g := by
  simp only [FinDist.expect_eq_sum, smul_eq_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (μ.nonneg i)]
  exact mul_le_mul_of_nonneg_left (h i) (μ.nonneg i)

private theorem bit_diff (x y : Bool) :
    |bit x - bit y| ≤ bit (x != y) ∧ bit (x != y) ≤ 1 := by
  cases x <;> cases y <;> norm_num [bit]

private theorem direct_bound (h : Fits T F δ k μ) : |μ.expect direct| ≤ δ := by
  have hc := h.2.2.2.2.2.2.2
  cases k with
  | mean => exact hc
  | share =>
    refine (abs_mean_le (g := affected) μ ?_).trans hc
    intro x
    have left (a b : Bool) : bit a ≤ bit (a || b) := by
      cases a <;> cases b <;> norm_num [bit]
    have right (a b : Bool) : bit b ≤ bit (a || b) := by
      cases a <;> cases b <;> norm_num [bit]
    unfold direct affected
    split
    · rw [abs_sub_comm]
      exact (bit_diff _ _).1.trans (right _ _)
    · rw [abs_sub_comm]
      exact (bit_diff _ _).1.trans (left _ _)

private theorem weighted_gain_bound (x : Response) (w : Bool) :
    |bit w * (bit x.y10 - bit x.y00)| ≤ bit w := by
  have hw := (bit_diff x.y10 x.y00).1.trans (bit_diff x.y10 x.y00).2
  cases w
  · simp [bit]
  · simpa [bit] using hw

private theorem gain_bound (μ : FinDist Response) :
    |μ.expect gain| ≤ μ.expect complier :=
  abs_mean_le μ (fun x ↦ weighted_gain_bound x _)

/-- Every table admitting some compliers has a sharp interval, even if other
compatible populations have no compliers. The two laws are finite mixtures of
the 64 pure response types. -/
theorem sharp (h : ∃ μ, Fits T F δ k μ ∧ 0 < μ.expect complier) :
    ∃ l ∈ positive (restrictions T F δ k) complier,
    ∃ u ∈ positive (restrictions T F δ k) complier,
      Fits T F δ k l ∧ Fits T F δ k u ∧
      identified T F δ k =
        Set.Icc (l.expect gain / l.expect complier) (u.expect gain / u.expect complier) := by
  obtain ⟨l, hl, u, hu, he⟩ := MomentBounds.sharp
    (gs := restrictions T F δ k) (d := complier) (n := gain)
    (by simpa only [meets_iff] using h) (fun μ _ ↦ gain_bound μ)
  exact ⟨l, hl, u, hu, meets_iff.mp (meets_of_mem (Finset.mem_filter.mp hl).1),
    meets_iff.mp (meets_of_mem (Finset.mem_filter.mp hu).1), identified_eq.trans he⟩

/-- A formula depending only on observed cells and the two caps. Return the empty
set when there is no compatible population with positive complier mass. -/
def interval (T : Table) (F δ : ℝ) (k : Cap) : Set ℝ :=
  let V := positive (restrictions T F δ k) complier
  let r := fun p : FinDist Response ↦ p.expect gain / p.expect complier
  if h : V.Nonempty then Set.Icc (V.inf' h r) (V.sup' h r) else ∅

/-- The finite interval formula is exact, with no restriction on the first stage. -/
theorem identified_eq_interval : identified T F δ k = interval T F δ k := by
  let V := positive (restrictions T F δ k) complier
  let r := fun p : FinDist Response ↦ p.expect gain / p.expect complier
  have hm (p : FinDist Response) (hp : p ∈ V) : r p ∈ identified T F δ k := by
    obtain ⟨ha, hb⟩ := Finset.mem_filter.mp hp
    exact ⟨p, meets_iff.mp (meets_of_mem ha), hb, rfl⟩
  by_cases h : V.Nonempty
  · obtain ⟨l, hl, u, hu, _, _, he⟩ := sharp (T := T) (F := F) (δ := δ) (k := k) (by
      simpa only [meets_iff] using positive_nonempty_iff.mp h)
    have hin (p : FinDist Response) (hp : p ∈ V) : r l ≤ r p ∧ r p ≤ r u := by
      have hx := hm p hp
      rw [he] at hx
      exact hx
    have el : V.inf' h r = r l :=
      le_antisymm (Finset.inf'_le r hl) (Finset.le_inf' h r fun p hp ↦ (hin p hp).1)
    have eu : V.sup' h r = r u :=
      le_antisymm (Finset.sup'_le h r fun p hp ↦ (hin p hp).2) (Finset.le_sup' r hu)
    rw [he]
    unfold interval
    rw [dite_eq_left h, el, eu]
  · unfold interval
    rw [dite_eq_right h]
    apply Set.eq_empty_of_forall_notMem
    rintro _ ⟨p, hp, hd, _⟩
    exact h (positive_nonempty_iff.mpr ⟨p, meets_iff.mpr hp, hd⟩)

/-- The deviation from the reduced form after removing the direct effect is
the signed defier contribution. Its magnitude is at most the actual defier share. -/
theorem reduced_form_bound (h : Fits T F δ k μ) :
    |T.v - T.w - μ.expect direct - μ.expect gain| ≤ μ.expect defier := by
  let z := fun x ↦ (t1 + u1) x - (t0 + u0) x
  have he : μ.expect z = T.v - T.w := by
    unfold z
    rw [expect_sub, FinDist.expect_add, FinDist.expect_add, h.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.1, h.2.2.2.2.1]
    ring
  rw [← he, ← expect_sub, ← expect_sub]
  apply abs_mean_le
  intro x
  have hx : z x - direct x - gain x = -(defier x * (bit x.y10 - bit x.y00)) := by
    cases h0 : x.d0 <;> cases h1 : x.d1 <;>
      simp [z, t0, t1, u0, u1, gain, direct, complier, defier, h0, h1, bit]
  rw [hx, abs_neg]
  exact weighted_gain_bound x _

/-- Uniform lower endpoint from the reduced form and both sensitivity caps. -/
def lo (T : Table) (F δ : ℝ) := (T.v - T.w - F - δ) / (T.s + F)

/-- Uniform upper endpoint from the reduced form and both sensitivity caps. -/
def hi (T : Table) (F δ : ℝ) := (T.v - T.w + F + δ) / (T.s + F)

/-- Both caps enter the numerator. The denominator contains the defier cap as well,
since a defier requires an additional complier at a fixed first stage. -/
theorem outer : identified T F δ k ⊆ Set.Icc (lo T F δ) (hi T F δ) := by
  rintro _ ⟨μ, h, hc, rfl⟩
  have hF := h.2.2.2.2.2.2.1
  have hm := complier_mass h
  have hs : 0 < T.s + F := by linarith
  have hr := abs_le.mp (reduced_form_bound h)
  have hd := abs_le.mp (direct_bound h)
  have hg := abs_le.mp (gain_bound μ)
  constructor
  · unfold lo
    rw [div_le_div_iff₀ hs hc]
    have h₁ : 0 ≤ μ.expect gain - (T.v - T.w - μ.expect defier - δ) := by linarith
    have h₂ : 0 ≤ μ.expect complier + μ.expect gain := by linarith
    nlinarith only [mul_nonneg hc.le h₁, mul_nonneg (sub_nonneg.mpr hF) h₂,
      congrArg (fun z ↦ z * μ.expect gain) hm]
  · unfold hi
    rw [div_le_div_iff₀ hc hs]
    have h₁ : 0 ≤ (T.v - T.w + μ.expect defier + δ) - μ.expect gain := by linarith
    have h₂ : 0 ≤ μ.expect complier - μ.expect gain := by linarith
    nlinarith only [mul_nonneg hc.le h₁, mul_nonneg (sub_nonneg.mpr hF) h₂,
      congrArg (fun z ↦ z * μ.expect gain) hm]

/-- A matched pair of extremal populations certifies sharpness of the simple bounds. -/
theorem sharp_of_witnesses (hs : 0 < T.s) {l u : FinDist Response}
    (hl : Fits T F δ k l) (hu : Fits T F δ k u)
    (el : l.expect gain / l.expect complier = lo T F δ)
    (eu : u.expect gain / u.expect complier = hi T F δ) :
    identified T F δ k = Set.Icc (lo T F δ) (hi T F δ) := by
  refine Set.Subset.antisymm outer ?_
  rw [identified_eq, ← el, ← eu]
  exact between (meets_iff.mpr hl) (meets_iff.mpr hu) (complier_pos hs hl) (complier_pos hs hu)

/-- Encode the library's group means for binary treatment and outcome. For this
interpretation the regressor and outcome are zero-one indicators. The algebraic
reduced-form identity below also holds for real-valued inputs. -/
def ofData {Ω : Type*} [Fintype Ω] (D : BinaryInstrumentData Ω) : Table where
  p := D.groupMean false D.regressor
  s := D.firstStage
  a := D.groupMean false (fun i ↦ D.regressor i * D.outcome i)
  v := D.contrast (fun i ↦ D.regressor i * D.outcome i)
  b := D.groupMean true (fun i ↦ (1 - D.regressor i) * D.outcome i)
  w := -D.contrast (fun i ↦ (1 - D.regressor i) * D.outcome i)

theorem reduced_form_ofData {Ω : Type*} [Fintype Ω] (D : BinaryInstrumentData Ω) :
    (ofData D).v - (ofData D).w = D.reducedForm := by
  let f := fun i ↦ D.regressor i * D.outcome i
  have he : (fun i ↦ (1 - D.regressor i) * D.outcome i) =
      (fun i ↦ 0 + (-1) * f i + D.outcome i) := by
    funext i
    unfold f
    ring
  change D.contrast f - -D.contrast (fun i ↦ (1 - D.regressor i) * D.outcome i) = _
  rw [he, D.contrast_affine, BinaryInstrumentData.reducedForm]
  ring

/-- With both caps zero a compatible table with positive first stage recovers
the library's Wald ratio. Compatibility remains a separate requirement. -/
theorem zero_caps {Ω : Type*} [Fintype Ω] (D : BinaryInstrumentData Ω)
    (hs : 0 < D.firstStage) (h : ∃ μ, Fits (ofData D) 0 0 k μ) :
    identified (ofData D) 0 0 k = {D.waldRatio} := by
  have hsub : identified (ofData D) 0 0 k ⊆ {D.waldRatio} := by
    have hb := outer (T := ofData D) (F := 0) (δ := 0) (k := k)
    unfold lo hi at hb
    rw [reduced_form_ofData, sub_zero, sub_zero, add_zero, add_zero, add_zero, Set.Icc_self] at hb
    exact hb
  obtain ⟨μ, hμ⟩ := h
  have hm : μ.expect gain / μ.expect complier ∈ identified (ofData D) 0 0 k :=
    ⟨μ, hμ, complier_pos hs hμ, rfl⟩
  refine Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr ?_)
  exact (Set.mem_singleton_iff.mp (hsub hm)) ▸ hm

/-- No untreated successes at baseline rule out every negative complier gain,
even when the reduced form alone would allow one. -/
theorem nonneg_of_no_untreated_success (h0 : T.b + T.w = 0) :
    identified T F δ k ⊆ Set.Ici 0 := by
  rintro _ ⟨μ, h, hc, rfl⟩
  apply div_nonneg _ hc.le
  have hle : μ.expect (fun x ↦ 0 - u0 x) ≤ μ.expect gain := by
    apply μ.expect_mono
    intro x
    cases hd : x.d0 <;> cases hd' : x.d1 <;> cases hy : x.y00 <;> cases ht : x.y10 <;>
      norm_num [u0, gain, complier, bit, hd, hd', hy, ht]
  rw [expect_sub μ (fun _ ↦ 0) u0, FinDist.expect_const, h.2.2.2.2.1, h0, sub_zero] at hle
  exact hle

end

end MathEconLib.Examples.Econometrics.JointIV
