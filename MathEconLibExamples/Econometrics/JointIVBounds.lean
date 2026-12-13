/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (with AI assistance)
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Binary instruments with simultaneous defiers and direct effects

One common population of response types generates both arms. A type is charged
once against the direct-effect budget if changing the instrument changes either
potential outcome at fixed treatment. The estimand holds the instrument at zero.

The worked conditional tables in (D,Y) order 00,01,10,11 are (8,6,3,3)/20
and (3,3,6,8)/20. We bound the effect for arbitrary nonnegative real weights
and exhibit two integer populations meeting all eight cells, both caps and
the two bounds. For other data the analytic bound can be loose. The companion
exact linear program uses every cell.
-/

@[expose] public section

namespace MathEconLib.Examples.JointIV

/-- Treatments by instrument, followed by outcomes in (instrument, treatment) order. -/
structure Response where
  d0 : Bool
  d1 : Bool
  y00 : Bool
  y01 : Bool
  y10 : Bool
  y11 : Bool

namespace Response

def bit (b : Bool) : ℤ := if b then 1 else 0
def observed0 (t : Response) : Bool := if t.d0 then t.y01 else t.y00
def observed1 (t : Response) : Bool := if t.d1 then t.y11 else t.y10
def stage (t : Response) : ℤ := bit t.d1 - bit t.d0
def reduced (t : Response) : ℤ := bit t.observed1 - bit t.observed0
def complier (t : Response) : ℤ := bit (!t.d0 && t.d1)
def defier (t : Response) : ℤ := bit (t.d0 && !t.d1)
def direct (t : Response) : ℤ := bit (t.y00 != t.y10 || t.y01 != t.y11)
def gain (t : Response) : ℤ := t.complier * (bit t.y01 - bit t.y00)

private theorem unit_bounds (t : Response) :
    t.complier = t.stage + t.defier ∧ 0 ≤ t.defier ∧
    t.reduced - t.defier - t.direct ≤ t.gain ∧
    t.gain ≤ t.reduced + t.defier + t.direct := by
  have h : ∀ a b c d e f : Bool,
      let r : Response := ⟨a,b,c,d,e,f⟩
      r.complier = r.stage + r.defier ∧ 0 ≤ r.defier ∧
      r.reduced - r.defier - r.direct ≤ r.gain ∧
      r.gain ≤ r.reduced + r.defier + r.direct := by decide +kernel
  exact h t.d0 t.d1 t.y00 t.y01 t.y10 t.y11

end Response

open Response

/-- Unnormalized weights, so the same code covers counts and probability masses. -/
noncomputable def total (P : List (ℝ × Response)) (f : Response → ℤ) : ℝ :=
  (P.map fun r ↦ r.1 * (f r.2 : ℝ)).sum

theorem joint_restrictions (P : List (ℝ × Response)) (hp : ∀ r ∈ P, 0 ≤ r.1) :
    total P complier = total P stage + total P defier ∧ 0 ≤ total P defier ∧
    total P reduced - total P defier - total P direct ≤ total P gain ∧
    total P gain ≤ total P reduced + total P defier + total P direct := by
  induction P with
  | nil => simp [total]
  | cons r P ih =>
    have hr := hp r (by simp)
    obtain ⟨hc, hd, hl, hu⟩ := ih (fun s h ↦ hp s (List.mem_cons_of_mem _ h))
    obtain ⟨h₁, h₂, h₃, h₄⟩ := unit_bounds r.2
    have a : (r.2.complier : ℝ) = r.2.stage + (r.2.defier : ℝ) := by exact_mod_cast h₁
    have b : (0 : ℝ) ≤ r.2.defier := by exact_mod_cast h₂
    have c : (r.2.reduced : ℝ) - r.2.defier - r.2.direct ≤ r.2.gain := by exact_mod_cast h₃
    have d : (r.2.gain : ℝ) ≤ (r.2.reduced : ℝ) + r.2.defier + r.2.direct := by
      exact_mod_cast h₄
    simp only [total, List.map_cons, List.sum_cons] at hc hd hl hu ⊢
    refine ⟨?_, add_nonneg (mul_nonneg hr b) hd, ?_, ?_⟩
    · linarith only [hc, congrArg (fun x ↦ r.1 * x) a]
    · linarith only [hl, mul_le_mul_of_nonneg_left c hr]
    · linarith only [hu, mul_le_mul_of_nonneg_left d hr]

/-- For a candidate interval inside [-1,1], the extremal defier share enters both
the numerator and the denominator. The first stage must be positive. -/
theorem joint_bounds (P : List (ℝ × Response)) (hp : ∀ r ∈ P, 0 ≤ r.1)
    {D E L U : ℝ} (hd : total P defier ≤ D) (he : total P direct ≤ E)
    (hs : 0 < total P stage) (hL : -1 ≤ L) (hU : U ≤ 1)
    (lo : L * (total P stage + D) ≤ total P reduced - D - E)
    (hi : total P reduced + D + E ≤ U * (total P stage + D)) :
    L ≤ total P gain / total P complier ∧ total P gain / total P complier ≤ U := by
  obtain ⟨hc, hn, hl, hu⟩ := joint_restrictions P hp
  rw [hc]
  have h := add_pos_of_pos_of_nonneg hs hn
  constructor
  · apply (le_div_iff₀ h).mpr
    linarith only [lo, hl, he, mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hd)]
  · apply (div_le_iff₀ h).mpr
    linarith only [hi, hu, he, mul_nonneg (sub_nonneg.mpr hU) (sub_nonneg.mpr hd)]

/-- The two tables imply first stage 8 and reduced form 2 in units of 1/20.
At most two units are defiers and at most one has a direct effect. -/
theorem example_bounds (P : List (ℝ × Response)) (hp : ∀ r ∈ P, 0 ≤ r.1)
    (hs : total P stage = 8) (hr : total P reduced = 2)
    (hd : total P defier ≤ 2) (he : total P direct ≤ 1) :
    -(1/10 : ℝ) ≤ total P gain / total P complier ∧
      total P gain / total P complier ≤ (1/2 : ℝ) := by
  apply joint_bounds P hp hd he <;> norm_num [hs, hr]

/-- A finite table of response types with multiplicities. -/
abbrev Counts := List (ℕ × Response)

def count (P : Counts) (f : Response → ℤ) : ℤ := (P.map fun r ↦ (r.1 : ℤ) * f r.2).sum

/-- The indicator of an observed cell in one arm. -/
def cell (z : Bool) (j : ℤ) (t : Response) : ℤ :=
  let d := if z then t.d1 else t.d0
  let y := if z then t.observed1 else t.observed0
  bit (2 * bit d + bit y == j)

/-- Counts in the four cells indexed by treatment then outcome, in each arm. -/
def cells (P : Counts) (z : Bool) : List ℤ :=
  [0,1,2,3].map fun j ↦ count P (cell z j)

/-- Explicit twenty-person population at the lower endpoint. -/
def lower : Counts :=
  [(3, ⟨false, false, false, false, false, false⟩),
   (1, ⟨false, false, false, false, true, false⟩),
   (4, ⟨false, true, false, true, false, true⟩),
   (5, ⟨false, true, true, false, true, false⟩),
   (1, ⟨false, true, true, true, true, true⟩),
   (2, ⟨true, false, true, false, true, false⟩),
   (1, ⟨true, true, false, false, false, false⟩),
   (3, ⟨true, true, false, true, false, true⟩)]

/-- Explicit twenty-person population at the upper endpoint. -/
def upper : Counts :=
  [(1, ⟨false, false, false, false, false, false⟩),
   (3, ⟨false, false, true, false, true, false⟩),
   (7, ⟨false, true, false, true, false, true⟩),
   (2, ⟨false, true, true, false, true, false⟩),
   (1, ⟨false, true, true, true, true, true⟩),
   (2, ⟨true, false, false, true, false, true⟩),
   (3, ⟨true, true, false, false, false, false⟩),
   (1, ⟨true, true, false, true, false, false⟩)]

/-- Check all cells and caps, not just the reduced form and first stage. -/
def Matches (P : Counts) : Prop :=
  cells P false = [8,6,3,3] ∧ cells P true = [3,3,6,8] ∧
    count P stage = 8 ∧ count P reduced = 2 ∧ count P defier = 2 ∧
    count P direct = 1 ∧ count P complier = 10

theorem endpoints : Matches lower ∧ count lower gain = -1 ∧
    Matches upper ∧ count upper gain = 5 := by
  unfold Matches
  decide +kernel

/-- Weights are in twentieths. The two redundant contrasts make the connection
between the full table and the moment bound explicit. -/
def Compatible (P : List (ℝ × Response)) : Prop :=
  (∀ r ∈ P, 0 ≤ r.1) ∧ total P stage = 8 ∧ total P reduced = 2 ∧
    total P defier ≤ 2 ∧ total P direct ≤ 1 ∧
    ([0,1,2,3].map fun j ↦ total P (cell false j)) = [8,6,3,3] ∧
    ([0,1,2,3].map fun j ↦ total P (cell true j)) = [3,3,6,8]

noncomputable def scaled (s : ℝ) (P : Counts) : List (ℝ × Response) :=
  P.map fun r ↦ (s * r.1, r.2)

private theorem total_scaled (s : ℝ) (P : Counts) (f : Response → ℤ) :
    total (scaled s P) f = s * count P f := by
  induction P with
  | nil => simp [total, scaled, count]
  | cons r P ih =>
    simp only [total, scaled, count, List.map_cons, List.sum_cons, Int.cast_add,
      Int.cast_mul, Int.cast_natCast, mul_add, mul_assoc] at ih ⊢
    rw [ih]

private theorem mix_total (s : ℝ) (f : Response → ℤ) :
    total (scaled (1 - s) lower ++ scaled s upper) f =
      (1 - s) * count lower f + s * count upper f := by
  rw [← total_scaled, ← total_scaled]
  simp only [total, List.map_append, List.sum_append]

private theorem scale_nonneg {s : ℝ} (hs : 0 ≤ s) {P : Counts}
    {r : ℝ × Response} (hr : r ∈ scaled s P) : 0 ≤ r.1 := by
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hr
  exact mul_nonneg hs (Nat.cast_nonneg _)

/-- Sharp identification for the complete worked table, including every interior
point. Equal complier mass at the two endpoints makes the mixing weight affine. -/
theorem example_sharp (b : ℝ) :
    (∃ P, Compatible P ∧ total P gain / total P complier = b) ↔
      -(1/10 : ℝ) ≤ b ∧ b ≤ (1/2 : ℝ) := by
  constructor
  · rintro ⟨P, ⟨hp, hs, hr, hd, he, _⟩, rfl⟩
    exact example_bounds P hp hs hr hd he
  rintro ⟨hb, hb'⟩
  let s := (10 * b + 1) / 6
  have hs : 0 ≤ s := by unfold s; linarith
  have ht : 0 ≤ 1 - s := by unfold s; linarith
  obtain ⟨⟨hl₀, hl₁, hls, hlr, hld, hle, hlc⟩, hlg,
    ⟨hu₀, hu₁, hus, hur, hud, hue, huc⟩, hug⟩ := endpoints
  simp only [cells, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hl₀ hl₁ hu₀ hu₁
  refine ⟨scaled (1 - s) lower ++ scaled s upper, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro r hr
    exact (List.mem_append.mp hr).elim (scale_nonneg ht) (scale_nonneg hs)
  · rw [mix_total, hls, hus]; norm_num; ring
  · rw [mix_total, hlr, hur]; norm_num; ring
  · rw [mix_total, hld, hud]; norm_num; linarith
  · rw [mix_total, hle, hue]; norm_num
  · obtain ⟨a₀, a₁, a₂, a₃⟩ := hl₀
    obtain ⟨b₀, b₁, b₂, b₃⟩ := hu₀
    norm_num [mix_total, a₀, a₁, a₂, a₃, b₀, b₁, b₂, b₃]
    (repeat' apply And.intro) <;> ring
  · obtain ⟨a₀, a₁, a₂, a₃⟩ := hl₁
    obtain ⟨b₀, b₁, b₂, b₃⟩ := hu₁
    norm_num [mix_total, a₀, a₁, a₂, a₃, b₀, b₁, b₂, b₃]
    (repeat' apply And.intro) <;> ring
  · rw [mix_total, mix_total, hlg, hug, hlc, huc]
    norm_num
    rw [show (1 - s) * 10 + s * 10 = 10 by ring]
    unfold s
    ring

end MathEconLib.Examples.JointIV
