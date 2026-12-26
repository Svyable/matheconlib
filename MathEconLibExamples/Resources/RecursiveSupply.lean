/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Resources.SharedSupply
public import Mathlib.Topology.Order.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Local supply with intermediate inputs

Gross output covers final orders and the inputs used in production. A single feasible
upper plan suffices to define the least balanced plan, even for nonlinear monotone
requirements. Capacity usage increases and margins decrease weakly with output.
Margins are net savings against outside sourcing before paying for shared infrastructure.
The accounting boundary includes only the goods specified by the caller.
-/

@[expose] public section

namespace MathEconLibExamples.RecursiveSupply

open SharedSupply

variable {ι : Type*} (R : (ι → ℝ) → ι → ℝ)

/-- Plans that supply at least the required amounts, allowing disposal of surplus. -/
def covers : Set (ι → ℝ) := {x | 0 ≤ x ∧ R x ≤ x}

/-- Interpret only when a covering plan exists. -/
noncomputable def gross : ι → ℝ := sInf (covers R)

/-- Every covering plan dominates the gross requirements. -/
theorem gross_le {x : ι → ℝ} (hx : x ∈ covers R) : gross R ≤ x :=
  csInf_le (show BddBelow (covers R) from ⟨0, fun _ h ↦ h.1⟩) hx

/-- Monotonicity and a single upper plan suffice. No contraction is required. -/
theorem gross_balance (hm : Monotone R) (h0 : 0 ≤ R 0) (h : (covers R).Nonempty) :
    0 ≤ gross R ∧ R (gross R) = gross R := by
  have hn : 0 ≤ gross R := le_csInf h fun _ hx ↦ hx.1
  have hu : R (gross R) ≤ gross R :=
    le_csInf h fun _ hx ↦ (hm (gross_le R hx)).trans hx.2
  exact ⟨hn, le_antisymm hu (gross_le R ⟨h0.trans (hm hn), hm hu⟩)⟩

/-- Increasing requirements weakly raises the least plan whenever both are feasible. -/
theorem gross_mono {S : (ι → ℝ) → ι → ℝ} (hs : Monotone S) (hs0 : 0 ≤ S 0)
    (h : (covers S).Nonempty) (hle : ∀ x, 0 ≤ x → R x ≤ S x) :
    gross R ≤ gross S := by
  obtain ⟨hn, hb⟩ := gross_balance S hs hs0 h
  exact gross_le R ⟨hn, (hle _ hn).trans hb.le⟩

variable [Fintype ι]

/-- Input coefficient A i j measures units of good i per unit of output j. -/
noncomputable def requirements (A : ι → ι → ℝ) (d x : ι → ℝ) (i : ι) : ℝ :=
  d i + ∑ j, A i j * x j

/-- Nonnegative technical coefficients give monotone requirements. -/
theorem requirements_mono (A : ι → ι → ℝ) (d : ι → ℝ) (ha : ∀ i j, 0 ≤ A i j) :
    Monotone (requirements A d) := by
  intro x y h i
  exact add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left (h j) (ha i j))

/-- A weighted input bound and enough slack for demand give a covering plan.
The scale can be chosen as the demand bound divided by one minus the input ratio. -/
theorem scaled_cover (A : ι → ι → ℝ) (d w : ι → ℝ) (q t : ℝ)
    (hw : 0 ≤ w) (ht : 0 ≤ t)
    (ha : ∀ i, (∑ j, A i j * w j) ≤ q * w i)
    (hd : ∀ i, d i ≤ (1 - q) * t * w i) :
    (fun i ↦ t * w i) ∈ covers (requirements A d) := by
  refine ⟨fun i ↦ mul_nonneg ht (hw i), ?_⟩
  intro i
  change d i + ∑ j, A i j * (t * w j) ≤ t * w i
  simp_rw [mul_left_comm (A i _) t, ← Finset.mul_sum]
  linarith [hd i, mul_le_mul_of_nonneg_left (ha i) ht]

/-- Successive rounds of input demand, starting with no production. -/
noncomputable def rounds (n : ℕ) : ι → ℝ := R^[n] 0

/-- The weighted certificate also controls the error after any number of rounds.
At zero rounds the bound is the entire covering plan. -/
theorem rounds_error (A : ι → ι → ℝ) (d w : ι → ℝ) (q t : ℝ)
    (hw : 0 ≤ w) (ht : 0 ≤ t) (hq : 0 ≤ q) (hd : 0 ≤ d)
    (ha : ∀ i j, 0 ≤ A i j)
    (hr : ∀ i, (∑ j, A i j * w j) ≤ q * w i)
    (hs : ∀ i, d i ≤ (1 - q) * t * w i) (n : ℕ) (i : ι) :
    let T := requirements A d
    0 ≤ gross T i - rounds T n i ∧ gross T i - rounds T n i ≤ t * q ^ n * w i := by
  let T := requirements A d
  have hc := scaled_cover A d w q t hw ht hr hs
  have hz : 0 ≤ T 0 := by simpa [T, requirements, funext_iff, Pi.le_def] using hd
  obtain ⟨hn, hb⟩ := gross_balance T (requirements_mono A d ha) hz ⟨_, hc⟩
  change 0 ≤ gross T i - rounds T n i ∧ gross T i - rounds T n i ≤ t * q ^ n * w i
  induction n generalizing i with
  | zero =>
    simpa [rounds] using And.intro (show 0 ≤ gross T i from hn i) (gross_le T hc i)
  | succ n ih =>
    have he : gross T i - rounds T (n + 1) i =
        ∑ j, A i j * (gross T j - rounds T n j) := by
      have hstep : rounds T (n + 1) = T (rounds T n) := Function.iterate_succ_apply' T n 0
      rw [hstep, ← congrFun hb i]
      simp [T, requirements, mul_sub, Finset.sum_sub_distrib]
    rw [he]
    refine ⟨Finset.sum_nonneg fun j _ ↦ mul_nonneg (ha i j) (ih j).1, ?_⟩
    calc
      _ ≤ ∑ j, A i j * (t * q ^ n * w j) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (ih j).2 (ha i j)
      _ = t * q ^ n * (∑ j, A i j * w j) := by
        simp_rw [mul_left_comm (A i _) (t * q ^ n), ← Finset.mul_sum]
      _ ≤ t * q ^ n * (q * w i) :=
        mul_le_mul_of_nonneg_left (hr i) (mul_nonneg ht (pow_nonneg hq n))
      _ = _ := by rw [pow_succ]; simp only [mul_assoc]

/-- A strict weighted productivity certificate gives uniqueness even among signed
solutions. No nonnegativity condition on the two candidate outputs is needed. -/
theorem balance_unique [Nonempty ι] (A : ι → ι → ℝ) (d w : ι → ℝ) (q : ℝ)
    (hw : ∀ i, 0 < w i) (hq : q < 1) (ha : ∀ i j, 0 ≤ A i j)
    (hr : ∀ i, (∑ j, A i j * w j) ≤ q * w i)
    {x y : ι → ℝ} (hx : requirements A d x = x) (hy : requirements A d y = y) :
    x = y := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun j ↦ |x j - y j| / w j) Finset.univ_nonempty
  let m := |x i - y i| / w i
  have hm : 0 ≤ m := div_nonneg (abs_nonneg _) (hw i).le
  have hb (j : ι) : |x j - y j| ≤ m * w j :=
    (div_le_iff₀ (hw j)).mp (hi j (Finset.mem_univ j))
  have he : x i - y i = ∑ j, A i j * (x j - y j) := by
    conv => lhs; rw [← congrFun hx i, ← congrFun hy i]
    simp [requirements, mul_sub, Finset.sum_sub_distrib]
  have bound : m * w i ≤ m * (q * w i) := by
    calc
      m * w i = |x i - y i| := div_mul_cancel₀ _ (hw i).ne'
      _ = |∑ j, A i j * (x j - y j)| := congrArg abs he
      _ ≤ ∑ j, |A i j * (x j - y j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, A i j * (m * w j) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (ha i j)]
        exact mul_le_mul_of_nonneg_left (hb j) (ha i j)
      _ = m * (∑ j, A i j * w j) := by
        simp_rw [mul_left_comm (A i _) m, ← Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hr i) hm
  have hz : m = 0 := by
    by_contra h
    exact (not_lt_of_ge bound) (mul_lt_mul_of_pos_left
      (mul_lt_of_lt_one_left (hw i) hq) (hm.lt_of_ne (Ne.symm h)))
  funext j
  have hj := hb j
  rw [hz, zero_mul] at hj
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hj (abs_nonneg _)))

/-- Gross output must fit sector limits and common capacity. Charges must fund the
facility and leave every industry strictly better off than its outside option. -/
def Viable (cap : ι → ℝ) (load : (ι → ℝ) → ℝ) (K : ℝ)
    (margin : (ι → ℝ) → ι → ℝ) (F : ℝ) : Prop :=
  ∃ x ∈ covers R, x ≤ cap ∧ load x ≤ K ∧ ∃ c, Funds (margin x) F c

/-- One balance calculation decides simultaneous physical and financial feasibility.
The upper plan need not satisfy capacity limits or pay for the facility. -/
theorem viable_iff [Nonempty ι] (hm : Monotone R) (h0 : 0 ≤ R 0)
    (h : (covers R).Nonempty) (cap : ι → ℝ) (load : (ι → ℝ) → ℝ) (K : ℝ)
    (margin : (ι → ℝ) → ι → ℝ) (F : ℝ) (hl : Monotone load)
    (hp : Antitone margin) (hf : 0 ≤ F) :
    Viable R cap load K margin F ↔
      gross R ≤ cap ∧ load (gross R) ≤ K ∧
      (∀ i, 0 < margin (gross R) i) ∧ F < ∑ i, margin (gross R) i := by
  rw [← funding_iff _ _ hf]
  constructor
  · rintro ⟨x, hx, hc, hk, c, hb, hg⟩
    have he := gross_le R hx
    exact ⟨he.trans hc, (hl he).trans hk, c, hb,
      fun i ↦ ⟨(hg i).1, (hg i).2.trans_le (hp he i)⟩⟩
  · obtain ⟨hn, he⟩ := gross_balance R hm h0 h
    exact fun hv ↦ ⟨gross R, ⟨hn, he.le⟩, hv⟩

/-- Two industries each deliver one unit. The first needs a half unit of the
second per unit produced, and the second needs a quarter unit of the first. -/
noncomputable def cycle (x : Bool → ℝ) (i : Bool) : ℝ :=
  if i then 1 + x false / 4 else 1 + x true / 2

private theorem cycle_mono : Monotone cycle := by
  intro x y h i
  cases i <;> simp [cycle] <;> linarith [h true, h false]

private theorem cycle_zero : 0 ≤ cycle 0 := by
  intro i
  cases i <;> norm_num [cycle]

private theorem cycle_cover : (covers cycle).Nonempty := by
  refine ⟨fun _ ↦ 2, fun _ ↦ by change (0 : ℝ) ≤ 2; norm_num, ?_⟩
  intro i
  cases i <;> norm_num [cycle]

/-- Exact gross outputs for the two-sector feedback example in issue 444. -/
theorem cycle_gross : gross cycle true = 10 / 7 ∧ gross cycle false = 12 / 7 := by
  have he := (gross_balance cycle cycle_mono cycle_zero cycle_cover).2
  have ht := congrFun he true
  have hf := congrFun he false
  simp only [cycle, ite_true, Bool.false_eq_true, ite_false] at ht hf
  constructor <;> linarith

/-- With sector caps of two, a unit load and private cost per gross unit, and
outside bills of four each, feedback raises required capacity and lowers the fee ceiling. -/
theorem cycle_viable (K F : ℝ) (hf : 0 ≤ F) :
    Viable cycle (fun _ ↦ 2) (fun x ↦ x true + x false) K (fun x i ↦ 4 - x i) F ↔
      22 / 7 ≤ K ∧ F < 34 / 7 := by
  rw [viable_iff _ cycle_mono cycle_zero cycle_cover _ _ _ _ _
    (fun _ _ h ↦ add_le_add (h true) (h false))
    (fun _ _ h i ↦ sub_le_sub_left (h i) _) hf]
  norm_num [Pi.le_def, Bool.forall_bool, Fintype.sum_bool, cycle_gross.1, cycle_gross.2]

/-- Three production rounds still miss positive quantities in both industries. -/
theorem cycle_shortfall :
    gross cycle true - rounds cycle 3 true = 3 / 56 ∧
    gross cycle false - rounds cycle 3 false = 5 / 56 := by
  norm_num [cycle_gross.1, cycle_gross.2, rounds, Function.iterate_succ_apply', cycle]

/-- At a unit input coefficient, zero demand admits distinct balances and
positive unit demand admits no covering plan. -/
theorem unit_boundary :
    let A : Unit → Unit → ℝ := fun _ _ ↦ 1
    requirements A 0 0 = 0 ∧ requirements A 0 1 = 1 ∧
      (0 : Unit → ℝ) ≠ 1 ∧ ¬ (covers (requirements A 1)).Nonempty := by
  dsimp
  refine ⟨?_, ?_, zero_ne_one, ?_⟩
  · funext i
    simp [requirements]
  · funext i
    simp [requirements]
  · rintro ⟨x, _, h⟩
    have hx := h ()
    norm_num [requirements] at hx

end MathEconLibExamples.RecursiveSupply
