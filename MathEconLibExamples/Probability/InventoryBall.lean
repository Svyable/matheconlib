/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Probability.InventoryTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact worst inventory regret in a finite Wasserstein ball

For each comparison order, price transport before maximizing over deterministic
demand shifts. The minimum over prices is attained. Mixing at most two shifts
attains the same value on the primal side. Finally maximize over grid orders.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.InventoryTransport

open MathEconLib.Probability MathEconLib.Probability.FinDist Finset

/-- A single budget permits a two-action optimizer. Its supporting price
certifies the upper bound even against randomization over the whole menu. -/
theorem two_actions {ι : Type*} [Finite ι] (C A : ι → ℝ) (r : ℝ)
    (hf : ∃ i, C i ≤ r) :
    ∃ (i j : ι) (t : unitInterval) (s : ℝ), 0 ≤ s ∧
      (t : ℝ) * C j + (1 - t) * C i ≤ r ∧
      ∀ k, A k ≤ (t : ℝ) * A j + (1 - t) * A i + s * (C k - r) := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨a, ha⟩ := hf
  obtain ⟨z, _, hz⟩ := exists_max_image univ A ⟨a, mem_univ _⟩
  by_cases he : ∃ i, C i ≤ r ∧ A z ≤ A i
  · obtain ⟨i, hi, h⟩ := he
    exact ⟨i, i, 0, 0, le_rfl, by simpa using hi,
      fun k ↦ by simpa using (hz k (mem_univ _)).trans h⟩
  have high : r < C z := lt_of_not_ge fun h ↦ he ⟨z, h, le_rfl⟩
  let L := univ.filter fun i ↦ C i ≤ r
  let H := univ.filter fun i ↦ r < C i
  have hH : H.Nonempty := ⟨z, mem_filter.mpr ⟨mem_univ _, high⟩⟩
  let slope := fun i j ↦ (A j - A i) / (C j - C i)
  let price := fun i ↦ H.sup' hH (slope i)
  obtain ⟨i, hi, hmin⟩ := exists_min_image L price
    ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
  have hci := (mem_filter.mp hi).2
  obtain ⟨j, hj, hmax⟩ := exists_mem_eq_sup' hH (slope i)
  have hcj := (mem_filter.mp hj).2
  have hd := sub_pos.mpr (hci.trans_lt hcj)
  have hs : 0 ≤ price i := by
    have hzi : A i < A z := lt_of_not_ge fun h ↦ he ⟨i, hci, h⟩
    exact (div_nonneg (sub_nonneg.mpr hzi.le) (sub_nonneg.mpr (hci.trans high.le))).trans
      (le_sup' (slope i) (show z ∈ H from mem_filter.mpr ⟨mem_univ _, high⟩))
  have line (k : ι) : A k - A i ≤ price i * (C k - C i) := by
    rcases le_or_gt (C k) r with hk | hk
    · obtain ⟨l, hl, hkl⟩ := exists_mem_eq_sup' hH (slope k)
      have hcl := (mem_filter.mp hl).2
      have h₁ := hmin k (mem_filter.mpr ⟨mem_univ _, hk⟩)
      change price i ≤ H.sup' hH (slope k) at h₁
      rw [hkl] at h₁
      have h₂ := (le_div_iff₀ (sub_pos.mpr (hk.trans_lt hcl))).mp h₁
      have h₃ := (div_le_iff₀ (sub_pos.mpr (hci.trans_lt hcl))).mp
        (show slope i l ≤ price i from le_sup' _ hl)
      linarith
    · exact (div_le_iff₀ (sub_pos.mpr (hci.trans_lt hk))).mp
        (show slope i k ≤ price i from le_sup' (slope i) (show k ∈ H from
          mem_filter.mpr ⟨mem_univ _, hk⟩))
  let t : unitInterval := ⟨(r - C i) / (C j - C i), div_nonneg (sub_nonneg.mpr hci) hd.le,
    (div_le_one hd).mpr (by linarith)⟩
  have ht : (t : ℝ) * (C j - C i) = r - C i := div_mul_cancel₀ _ hd.ne'
  have heq : A j - A i = price i * (C j - C i) := (div_eq_iff hd.ne').mp hmax.symm
  refine ⟨i, j, t, price i, hs, by linarith, fun k ↦ ?_⟩
  have hh : (t : ℝ) * (A j - A i) = price i * (r - C i) := by
    rw [heq, mul_left_comm, ht]
  linarith [line k]

variable {α : Type*} [Fintype α] [LinearOrder α]

/-- The adversary sends each nominal label through one of two maps,
choosing the second with probability t. -/
def plan (p : FinDist α) (f g : α → α) (t : unitInterval) : FinDist (α × α) :=
  mixture t (p.map fun i ↦ (i, g i)) (p.map fun i ↦ (i, f i))

private theorem plan_expect (p : FinDist α) (f g : α → α) (t : unitInterval)
    (v : α × α → ℝ) :
    (plan p f g t).expect v =
      (t : ℝ) * p.expect (fun i ↦ v (i, g i)) +
      (1 - t) * p.expect (fun i ↦ v (i, f i)) := by
  rw [plan, expect_mixture, expect_map, expect_map]
  rfl

private theorem plan_rows (p : FinDist α) (f g : α → α) (t : unitInterval) (i : α) :
    ∑ j, plan p f g t (i, j) = p i := by
  have h := plan_expect p f g t (fun z ↦ if i = z.1 then 1 else 0)
  simp only [FinDist.expect, Fintype.sum_prod_type, smul_eq_mul, mul_ite, mul_one, mul_zero,
    sum_ite_eq, mem_univ, ite_true, pmf_eq_coe] at h
  rw [sum_comm] at h
  simp only [sum_ite_eq, mem_univ, ite_true] at h
  linarith

private theorem plan_feasible (p : FinDist α) (f g : α → α) (t : unitInterval)
    (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) :
    wasserstein p ((plan p f g t).map Prod.snd) w ≤ (plan p f g t).lineCost w := by
  refine wasserstein_le _ _ _ hw _ (plan_rows p f g t) (fun j ↦ ?_)
  rw [map_apply, sum_filter, Fintype.sum_prod_type]
  simp only [sum_ite_eq', mem_univ, ite_true]

private theorem metric (c : FinDist (α × α)) (b : ℝ) (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) :
    c.lineCost w = c.expect (fun z ↦ |demand b w z.1 - demand b w z.2|) := by
  simp only [distance_eq b w hw, FinDist.expect, smul_eq_mul, pmf_eq_coe, Fintype.sum_prod_type,
    lineCost]

variable [Nonempty α]

/-- The dual objective at a nonnegative transport price s for terminal payoff v. -/
def envelope (p : FinDist α) (b : ℝ) (w v : α → ℝ) (r s : ℝ) : ℝ :=
  s * r + p.expect fun i ↦ univ.sup' univ_nonempty fun j ↦
    v j - s * |demand b w i - demand b w j|

theorem envelope_bound (p q : FinDist α) (b : ℝ) (w v : α → ℝ) (hw : ∀ a, 0 ≤ w a)
    {r s : ℝ} (hq : wasserstein p q w ≤ r) (hs : 0 ≤ s) :
    q.expect v ≤ envelope p b w v r s := by
  let c := p.quantileCoupling q
  let D := fun z : α × α ↦ |demand b w z.1 - demand b w z.2|
  let F := fun i ↦ univ.sup' univ_nonempty fun j ↦ v j - s * |demand b w i - demand b w j|
  have h : (c.map Prod.snd).expect v - s * c.expect D ≤ (c.map Prod.fst).expect F := by
    rw [expect_map, expect_map, ← smul_eq_mul, ← expect_smul, ← expect_sub]
    refine c.expect_mono _ _ fun z ↦ ?_
    exact le_sup' (fun j ↦ v j - s * |demand b w z.1 - demand b w j|) (mem_univ z.2)
  rw [show c.map Prod.snd = q from quantileCoupling_snd p q,
    show c.map Prod.fst = p from quantileCoupling_fst p q] at h
  have hc : c.expect D ≤ r := (metric c b w hw).symm.le.trans hq
  change q.expect v ≤ s * r + p.expect F
  linarith [mul_le_mul_of_nonneg_left hc hs]

/-- A primal and a dual optimizer for every finite payoff. No positive radius,
strict gap or full-support hypothesis is needed. -/
theorem attain (p : FinDist α) (b : ℝ) (w v : α → ℝ) (hw : ∀ a, 0 ≤ w a)
    {r : ℝ} (hr : 0 ≤ r) :
    ∃ (f g : α → α) (t : unitInterval) (s : ℝ), 0 ≤ s ∧
      let q := (plan p f g t).map Prod.snd
      wasserstein p q w ≤ r ∧ q.expect v = envelope p b w v r s := by
  let D := fun i j ↦ |demand b w i - demand b w j|
  let C := fun k : α → α ↦ p.expect fun i ↦ D i (k i)
  let A := fun k : α → α ↦ p.expect fun i ↦ v (k i)
  have hzero : C id = 0 := by simp [C, D, FinDist.expect_const]
  obtain ⟨f, g, t, s, hs, hc, ha⟩ := two_actions C A r ⟨id, hzero.le.trans hr⟩
  let q := (plan p f g t).map Prod.snd
  have hq : wasserstein p q w ≤ r := by
    apply (plan_feasible p f g t w hw).trans
    rw [metric _ b w hw, plan_expect]
    exact hc
  refine ⟨f, g, t, s, hs, hq, le_antisymm (envelope_bound p q b w v hw hq hs) ?_⟩
  let F := fun i j ↦ v j - s * D i j
  choose k _ hk using fun i ↦ exists_mem_eq_sup' univ_nonempty (F i)
  have he : envelope p b w v r s = s * r + (A k - s * C k) := by
    change s * r + p.expect (fun i ↦ univ.sup' univ_nonempty (F i)) = _
    simp_rw [hk]
    unfold A C
    rw [← smul_eq_mul s (p.expect _), ← expect_smul, ← expect_sub]
    rfl
  rw [he, expect_map, plan_expect]
  change s * r + (A k - s * C k) ≤ (t : ℝ) * A g + (1 - t) * A f
  linarith [ha k]

/-- The exact robust value for a fixed comparison payoff. -/
def robust (p : FinDist α) (b : ℝ) (w v : α → ℝ) (r : ℝ) : ℝ :=
  sInf (envelope p b w v r '' Set.Ici 0)

theorem robust_eq (p : FinDist α) (b : ℝ) (w v : α → ℝ) (hw : ∀ a, 0 ≤ w a)
    {r : ℝ} (hr : 0 ≤ r) :
    ∃ (f g : α → α) (t : unitInterval) (s : ℝ), 0 ≤ s ∧
      let q := (plan p f g t).map Prod.snd
      wasserstein p q w ≤ r ∧ q.expect v = robust p b w v r ∧
      robust p b w v r = envelope p b w v r s ∧
      ∀ q' : FinDist α, wasserstein p q' w ≤ r → q'.expect v ≤ robust p b w v r := by
  obtain ⟨f, g, t, s, hs, hq, he⟩ := attain p b w v hw hr
  let q := (plan p f g t).map Prod.snd
  have hmin : IsLeast (envelope p b w v r '' Set.Ici 0) (q.expect v) := by
    refine ⟨⟨s, hs, he.symm⟩, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    exact envelope_bound p q b w v hw hq ha
  have hv : robust p b w v r = q.expect v := hmin.csInf_eq
  exact ⟨f, g, t, s, hs, hq, hv.symm, hv.trans he, fun q' h ↦
    (envelope_bound p q' b w v hw h hs).trans_eq (hv.trans he).symm⟩

/-- Each real order is weakly dominated in expected cost by some demand label.
On the gap containing y, risk is affine, so one endpoint is no worse. -/
theorem grid_order (q : FinDist α) (b : ℝ) (w : α → ℝ) {u o : ℝ}
    (hu : 0 ≤ u) (ho : 0 ≤ o) (y : ℝ) :
    ∃ i, risk q b w u o (demand b w i) ≤ risk q b w u o y := by
  let d := demand b w
  let L := univ.filter fun i ↦ d i ≤ y
  let H := univ.filter fun i ↦ y < d i
  by_cases hl : L.Nonempty
  · obtain ⟨l, h₁, h₂⟩ := exists_max_image L d hl
    have hly := (mem_filter.mp h₁).2
    by_cases hh : H.Nonempty
    · obtain ⟨h, h₃, h₄⟩ := exists_min_image H d hh
      have hyh := (mem_filter.mp h₃).2.le
      let slope := fun i ↦ if d i ≤ y then o else -u
      have affine (z : ℝ) (hz : d l ≤ z) (hz' : z ≤ d h) :
          risk q b w u o z = risk q b w u o y + (z - y) * q.expect slope := by
        unfold risk
        rw [← smul_eq_mul, ← expect_smul, ← expect_add]
        apply congrArg q.expect
        funext i
        change loss u o z (d i) = loss u o y (d i) + (z - y) * slope i
        by_cases hi : d i ≤ y
        · have hij := (h₂ i (mem_filter.mpr ⟨mem_univ _, hi⟩)).trans hz
          simp only [loss, slope, ite_eq_left hi, max_eq_right (sub_nonpos.mpr hi),
            max_eq_left (sub_nonneg.mpr hi), max_eq_right (sub_nonpos.mpr hij),
            max_eq_left (sub_nonneg.mpr hij)]
          ring
        · have hij := hz'.trans (h₄ i (mem_filter.mpr ⟨mem_univ _, lt_of_not_ge hi⟩))
          have hy := (lt_of_not_ge hi).le
          simp only [loss, slope, ite_eq_right hi, max_eq_left (sub_nonneg.mpr hy),
            max_eq_right (sub_nonpos.mpr hy), max_eq_left (sub_nonneg.mpr hij),
            max_eq_right (sub_nonpos.mpr hij)]
          ring
      rcases le_total 0 (q.expect slope) with hs | hs
      · exact ⟨l, (affine _ le_rfl (hly.trans hyh)).trans_le
          (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hly) hs))⟩
      · exact ⟨h, (affine _ (hly.trans hyh) le_rfl).trans_le
          (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hyh) hs))⟩
    · refine ⟨l, q.expect_mono _ _ fun i ↦ ?_⟩
      have hi : d i ≤ y := le_of_not_gt fun ht ↦ hh ⟨i, mem_filter.mpr ⟨mem_univ _, ht⟩⟩
      have hil := h₂ i (mem_filter.mpr ⟨mem_univ _, hi⟩)
      change loss u o (d l) (d i) ≤ loss u o y (d i)
      simp only [loss, max_eq_right (sub_nonpos.mpr hi), max_eq_right (sub_nonpos.mpr hil),
        max_eq_left (sub_nonneg.mpr hi), max_eq_left (sub_nonneg.mpr hil)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith) ho)
  · obtain ⟨h, _, hm⟩ := exists_min_image univ d univ_nonempty
    have hy : y ≤ d h := le_of_not_gt fun ht ↦ hl ⟨h, mem_filter.mpr ⟨mem_univ _, ht.le⟩⟩
    refine ⟨h, q.expect_mono _ _ fun i ↦ ?_⟩
    have hi := hm i (mem_univ _)
    have hyi := hy.trans hi
    change loss u o (d h) (d i) ≤ loss u o y (d i)
    simp only [loss, max_eq_left (sub_nonneg.mpr hi), max_eq_left (sub_nonneg.mpr hyi),
      max_eq_right (sub_nonpos.mpr hi), max_eq_right (sub_nonpos.mpr hyi)]
    exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) hu) le_rfl

/-- Loss difference from replacing the fixed order x with the grid order i. -/
def advantage (b : ℝ) (w : α → ℝ) (u o x : ℝ) (i j : α) : ℝ :=
  loss u o x (demand b w j) - loss u o (demand b w i) (demand b w j)

/-- Maximum over benchmark orders of their price-minimized transport envelopes. -/
def worst (p : FinDist α) (b : ℝ) (w : α → ℝ) (u o x r : ℝ) : ℝ :=
  univ.sup' univ_nonempty fun i ↦ robust p b w (advantage b w u o x i) r

omit [Nonempty α] in
private theorem saving (q : FinDist α) (b : ℝ) (w : α → ℝ) (u o x : ℝ) (i : α) :
    q.expect (advantage b w u o x i) =
      risk q b w u o x - risk q b w u o (demand b w i) := by
  unfold advantage risk
  rw [FinDist.expect_sub]

/-- The formula is exact for fixed x and arbitrary real alternative orders.
The witness includes a worst demand law, a best response under it and a
minimizing price for the winning comparison. -/
theorem worst_exact (p : FinDist α) (b : ℝ) (w : α → ℝ) (hw : ∀ a, 0 ≤ w a)
    {u o r : ℝ} (hu : 0 ≤ u) (ho : 0 ≤ o) (hr : 0 ≤ r) (x : ℝ) :
    ∃ (f g : α → α) (t : unitInterval) (i : α) (s : ℝ), 0 ≤ s ∧
      let q := (plan p f g t).map Prod.snd
      wasserstein p q w ≤ r ∧
      (∀ y, risk q b w u o (demand b w i) ≤ risk q b w u o y) ∧
      risk q b w u o x - risk q b w u o (demand b w i) = worst p b w u o x r ∧
      worst p b w u o x r = envelope p b w (advantage b w u o x i) r s ∧
      ∀ q' : FinDist α, wasserstein p q' w ≤ r → ∀ y,
        risk q' b w u o x - risk q' b w u o y ≤ worst p b w u o x r := by
  let V := fun i ↦ robust p b w (advantage b w u o x i) r
  have bound (q : FinDist α) (hq : wasserstein p q w ≤ r) (y : ℝ) :
      risk q b w u o x - risk q b w u o y ≤ worst p b w u o x r := by
    obtain ⟨j, hj⟩ := grid_order q b w hu ho y
    obtain ⟨_, _, _, _, _, _, _, _, hv⟩ := robust_eq p b w (advantage b w u o x j) hw hr
    have h := hv q hq
    rw [saving] at h
    exact (sub_le_sub_left hj _).trans (h.trans (le_sup' V (mem_univ j)))
  obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' univ_nonempty V
  obtain ⟨f, g, t, s, hs, hq, he, hd, _⟩ := robust_eq p b w (advantage b w u o x i) hw hr
  rw [saving] at he
  have eq := he.trans hi.symm
  refine ⟨f, g, t, i, s, hs, hq, fun y ↦ ?_, eq, hi.trans hd, bound⟩
  have h := bound _ hq y
  linarith [h.trans_eq eq.symm]

/-- For a nominal optimizer, the exact value respects the sharp transfer ceiling. -/
theorem worst_le (p : FinDist α) (b : ℝ) (w : α → ℝ) (hw : ∀ a, 0 ≤ w a)
    {u o r x : ℝ} (hu : 0 ≤ u) (ho : 0 ≤ o) (hr : 0 ≤ r)
    (hx : ∀ y, risk p b w u o x ≤ risk p b w u o y) :
    worst p b w u o x r ≤ (u + o) * r := by
  obtain ⟨_, _, _, i, _, _, hq, _, he, _⟩ := worst_exact p b w hw hu ho hr x
  rw [← he]
  exact (regret p _ b w hw hu ho (hx (demand b w i))).trans
    (mul_le_mul_of_nonneg_left hq (add_nonneg hu ho))

private theorem binary_eval (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (u o : ℝ) :
    let p := binary t ht ht'
    let w := fun _ : Fin 2 ↦ (1 : ℝ)
    risk p 1 w u o 0 - risk p 1 w u o 1 = u - (u + o) * t := by
  have h (i : Fin 2) : binary t ht ht' i = if i = 0 then t else 1 - t := rfl
  intro p w
  simp only [risk, FinDist.expect, Fin.sum_univ_two, demand, smul_eq_mul, pmf_eq_coe, p, w, h]
  norm_num [loss]
  ring

/-- On the unit binary grid with order zero, move min(r,t) of the nominal
zero-demand mass t to demand one. The resulting law attains worst regret.
The first maximum accounts for the optimal response and the second for saturation. -/
theorem binary_ball {u o r t : ℝ} (hu : 0 ≤ u) (ho : 0 ≤ o) (hr : 0 ≤ r)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    let w := fun _ : Fin 2 ↦ (1 : ℝ)
    let p := binary t ht ht'
    let a := max 0 (t - r)
    ∃ q : FinDist (Fin 2), q 0 = a ∧ wasserstein p q w ≤ r ∧
      worst p 1 w u o 0 r = max 0 (u - (u + o) * a) ∧
      worst p 1 w u o 0 r = risk q 1 w u o 0 - min (risk q 1 w u o 0) (risk q 1 w u o 1) := by
  intro w p a
  have ha : 0 ≤ a := le_max_left _ _
  have hat : a ≤ t := max_le ht (sub_le_self _ hr)
  let q := binary a ha (hat.trans ht')
  have hp (i : Fin 2) : p i = if i = 0 then t else 1 - t := rfl
  have hq (i : Fin 2) : q i = if i = 0 then a else 1 - a := rfl
  have hw : ∀ i, 0 ≤ w i := fun _ ↦ zero_le_one
  have hd : wasserstein p q w ≤ r := by
    rw [wasserstein, quantile_lineCost]
    norm_num [w, belowMass, sum_filter, Fin.sum_univ_two, hp, hq,
      abs_of_nonneg (sub_nonneg.mpr hat)]
    linarith [show t - r ≤ a from le_max_right _ _]
  obtain ⟨f, g, l, i, s, _, hz, _, he, _, hall⟩ := worst_exact p 1 w hw hu ho hr 0
  let z := (plan p f g l).map Prod.snd
  have hb : risk z 1 w u o 0 - risk z 1 w u o 1 ≤ u - (u + o) * a := by
    rcases le_total 0 (t - r) with h | h
    · have hh := transfer p z 1 w hw hu ho 0 1
      have hle := mul_le_mul_of_nonneg_left hz (add_nonneg hu ho)
      have hv : risk p 1 w u o 0 - risk p 1 w u o 1 = u - (u + o) * t :=
        binary_eval t ht ht' u o
      rw [show a = t - r from max_eq_right h]
      linarith
    · rw [show a = 0 from max_eq_left h, mul_zero, sub_zero]
      unfold risk
      rw [← FinDist.expect_sub]
      conv_rhs => rw [← z.expect_const u]
      refine z.expect_mono _ _ fun j ↦ ?_
      have hj : j = 0 ∨ j = 1 := by omega
      rcases hj with rfl | rfl <;> simp only [demand, w, Fin.sum_univ_two] <;>
        norm_num [loss]
      linarith
  have hv : risk q 1 w u o 0 - risk q 1 w u o 1 = u - (u + o) * a :=
    binary_eval a ha (hat.trans ht') u o
  have hval : worst p 1 w u o 0 r = max 0 (u - (u + o) * a) := by
    apply le_antisymm
    · rw [← he]
      have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl | rfl
      · rw [show demand 1 w 0 = 0 by simp only [demand, w, Fin.sum_univ_two]; norm_num, sub_self]
        exact le_max_left _ _
      · rw [show demand 1 w 1 = 1 by simp only [demand, w, Fin.sum_univ_two]; norm_num]
        exact hb.trans (le_max_right _ _)
    · exact max_le (by simpa using hall q hd 0) (hv.symm.trans_le (hall q hd 1))
  refine ⟨q, by simp [hq], hd, hval, ?_⟩
  rw [hval, ← hv]
  simp only [max_def, min_def]
  split_ifs <;> linarith

/-- One deterministic map need not suffice. Starting from certain zero demand,
a radius of 3/4 permits positive regret but cannot move the entire atom. -/
theorem splitting_required :
    let w := fun _ : Fin 2 ↦ (1 : ℝ)
    let p := binary 1 zero_le_one le_rfl
    worst p 1 w 1 1 0 (3/4) = 1/2 ∧
      ∀ f : Fin 2 → Fin 2, wasserstein p (p.map f) w ≤ 3/4 →
        ∀ y, risk (p.map f) 1 w 1 1 0 ≤ risk (p.map f) 1 w 1 1 y := by
  intro w p
  obtain ⟨q, _, _, h, _⟩ := binary_ball (u := 1) (o := 1) (r := 3/4)
    zero_le_one zero_le_one (by norm_num) zero_le_one (le_refl 1)
  constructor
  · norm_num at h
    exact h
  intro f hf y
  have hp (i : Fin 2) : p i = if i = 0 then 1 else 1 - 1 := rfl
  have hz : f 0 = 0 := by
    by_contra hn
    rw [wasserstein, quantile_lineCost] at hf
    norm_num [belowMass, w, map_apply, sum_filter, Fin.sum_univ_two, hp, hn] at hf
  unfold risk
  rw [expect_map, expect_map]
  simp only [FinDist.expect, smul_eq_mul, pmf_eq_coe, Fin.sum_univ_two, hp, Function.comp_apply,
    hz, demand, w]
  norm_num [loss]
  exact add_nonneg (le_max_right _ _) (le_max_right _ _)

end MathEconLib.Examples.InventoryTransport
