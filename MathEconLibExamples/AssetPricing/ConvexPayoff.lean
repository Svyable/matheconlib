/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLibExamples.AssetPricing.IntervalDP
public import MathEconLibExamples.AssetPricing.StrikeInterval
public import MathEconLib.ForMathlib.Analysis.Convex.Hinge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Convex payoff transfer from call compression

On the finite union of observed prices and conditional means, Jingyuan Li's
finite hinge decomposition admits an exact slope-variation budget. Two
extra exterior points recover the difference of the outside secants.
The affine part cancels because compression preserves total mass and mean.
Consequently the worst convex one-Lipschitz payoff loss is twice the call
loss; an absolute-distance payoff attains it whenever a worst strike exists.
-/
@[expose] public noncomputable section

open Finset MathEconLib.Probability
namespace MathEconLib.Examples.CompressedCall.ConvexPayoff

/-- The real-line one-Lipschitz inequality, in absolute-value form. -/
def OneLipschitz (f : ℝ → ℝ) : Prop :=
  ∀ u v, |f u - f v| ≤ |u - v|

/-- The hinge decomposition on a finite nonempty set can be chosen with
total hinge mass at most two if the convex payoff is one-Lipschitz.
The two outside secants account for all interior hinge mass. -/
theorem bounded_hinges (f : ℝ → ℝ) (hc : ConvexOn ℝ Set.univ f)
    (hlip : OneLipschitz f) (P : Finset ℝ) (hP : P.Nonempty) :
    ∃ (a c : ℝ) (w : ℝ → ℝ), (∀ t, 0 ≤ w t) ∧
      (∑ k ∈ P, w k) ≤ 2 ∧
      ∀ z ∈ P, f z = c + a * z + ∑ k ∈ P, w k * max (k-z) 0 := by
  classical
  let l := P.min' hP
  let u := P.max' hP
  have hl : l ∈ P := P.min'_mem hP
  have hu : u ∈ P := P.max'_mem hP
  have hlo : ∀ z ∈ P, l ≤ z := fun z hz => P.min'_le z hz
  have hhi : ∀ z ∈ P, z ≤ u := fun z hz => P.le_max' z hz
  have hlu : l ≤ u := hlo u hu
  have hleft : l-1 ∉ P := fun h => by linarith [hlo _ h]
  have hright : u+1 ∉ P := fun h => by linarith [hhi _ h]
  have hleft' : l-1 ∉ insert (u+1) P := by
    intro h
    rcases mem_insert.mp h with e | e
    · linarith
    · exact hleft e
  let Q := insert (l-1) (insert (u+1) P)
  have hsubset : (↑Q : Set ℝ) ⊆ Set.univ := Set.subset_univ _
  obtain ⟨a,c,w,hw,hrep,_,_⟩ := hc.exists_eq_affine_add_sum_hinge Q hsubset
  have hpQ : ∀ z ∈ P, z ∈ Q :=
    fun z hz => mem_insert_of_mem (mem_insert_of_mem hz)
  have hlQ : l-1 ∈ Q := mem_insert_self _ _
  have huQ : u+1 ∈ Q := mem_insert_of_mem (mem_insert_self _ _)
  let A := a - w (u+1)
  let C := c + w (u+1) * (u+1)
  have rep (z : ℝ) (hz : z ∈ Q) (hlo' : l-1 ≤ z) (hhi' : z ≤ u+1) :
      f z = C + A*z + ∑ k ∈ P, w k * max (k-z) 0 := by
    rw [hrep z hz]
    change c + a*z + ∑ k ∈ insert (l-1) (insert (u+1) P), w k * max (k-z) 0 = _
    rw [sum_insert hleft', sum_insert hright, max_eq_right (sub_nonpos.mpr hlo'),
      mul_zero, zero_add, max_eq_left (sub_nonneg.mpr hhi')]
    dsimp [C,A]
    ring
  have hdiff :
      (∑ k ∈ P, w k * max (k-(l-1)) 0) - (∑ k ∈ P, w k * max (k-l) 0) =
        ∑ k ∈ P, w k := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun k hk => ?_
    rw [max_eq_left (by linarith [hlo k hk] : 0 ≤ k-(l-1)),
      max_eq_left (sub_nonneg.mpr (hlo k hk))]
    ring
  have hzero (t : ℝ) (ht : u ≤ t) : ∑ k ∈ P, w k * max (k-t) 0 = 0 := by
    refine sum_eq_zero fun k hk => ?_
    rw [max_eq_right (sub_nonpos.mpr ((hhi k hk).trans ht)), mul_zero]
  have leftSlope : f l - f (l-1) = A - ∑ k ∈ P, w k := by
    rw [rep l (hpQ l hl) (by linarith) (by linarith),
      rep (l-1) hlQ le_rfl (by linarith)]
    nlinarith only [hdiff]
  have rightSlope : f (u+1) - f u = A := by
    rw [rep (u+1) huQ (by linarith) le_rfl, rep u (hpQ u hu) (by linarith)
      (by linarith), hzero (u+1) (by linarith), hzero u le_rfl]
    ring
  have h1 := (abs_le.mp (hlip l (l-1))).1
  have h2 := (abs_le.mp (hlip (u+1) u)).2
  rw [show |l-(l-1)| = (1 : ℝ) by rw [show l-(l-1) = 1 by ring, abs_one]] at h1
  rw [show |u+1-u| = (1 : ℝ) by rw [show u+1-u = 1 by ring, abs_one]] at h2
  refine ⟨A,C,w,hw,by linarith only [leftSlope,rightSlope,h1,h2],?_⟩
  intro z hz
  exact rep z (hpQ z hz) (by linarith [hlo z hz]) (by linarith [hhi z hz])

variable {S B : Type*} [Fintype S] [Fintype B] [DecidableEq B]
  (x : S → ℝ) (r : S → B) (p : FinDist S)

/-- Value lost by pricing a payoff at report-wise conditional means. -/
def payoffGap (f : ℝ → ℝ) : ℝ :=
  p.expect (fun i => f (x i)) -
    ∑ b, p.probEvent {i | r i = b} * f ((p.conditionalOnOrSelf {i | r i = b}).expect x)

private theorem total_expect (g : S → ℝ) :
    (∑ b, p.probEvent {i | r i = b} * (p.conditionalOnOrSelf {i | r i = b}).expect g)
      = p.expect g := by
  calc
    _ = ∑ b, ∑ i ∈ univ with r i = b, p.pmf i * g i := by
      refine sum_congr rfl fun b _ => ?_
      have h := p.probEvent_smul_expect_conditionalOnOrSelf {i | r i = b} g
      rw [smul_eq_mul, FinDist.expect_eq_sum p (fun i => if i ∈ {j | r j = b} then g i else 0)] at h
      rw [h, sum_filter]
      simp only [Set.mem_ofPred_eq, smul_eq_mul, mul_ite, mul_zero]
    _ = _ := by
      rw [FinDist.expect_eq_sum]
      simp only [smul_eq_mul]
      rw [← sum_fiberwise univ r]

private theorem total_mass :
    (∑ b, p.probEvent {i | r i = b}) = 1 := by
  simpa only [FinDist.expect_const, mul_one] using total_expect r p (fun _ => (1 : ℝ))

private theorem gap_const (c : ℝ) : payoffGap x r p (fun _ => c) = 0 := by
  unfold payoffGap
  rw [FinDist.expect_const, ← sum_mul, total_mass r p, one_mul, sub_self]

private theorem gap_id : payoffGap x r p (fun z => z) = 0 := by
  unfold payoffGap
  rw [total_expect r p x, sub_self]

private theorem gap_add (f g : ℝ → ℝ) :
    payoffGap x r p (fun z => f z + g z) =
      payoffGap x r p f + payoffGap x r p g := by
  simp only [payoffGap,FinDist.expect_eq_sum,smul_eq_mul,mul_add,sum_add_distrib]
  ring

private theorem gap_scale (a : ℝ) (f : ℝ → ℝ) :
    payoffGap x r p (fun z => a*f z) = a * payoffGap x r p f := by
  simp only [payoffGap,FinDist.expect_eq_sum,smul_eq_mul]
  let m := fun b => (p.conditionalOnOrSelf {i | r i = b}).expect x
  have h1 : (∑ i, p.pmf i * (a * f (x i))) = a * ∑ i, p.pmf i * f (x i) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have h2 : (∑ b, p.probEvent {i | r i = b} * (a * f (m b))) =
      a * ∑ b, p.probEvent {i | r i = b} * f (m b) := by
    rw [mul_sum]
    exact sum_congr rfl fun b _ => by ring
  change (∑ i, p.pmf i * (a*f (x i))) -
      (∑ b, p.probEvent {i | r i = b} * (a*f (m b))) =
      a * ((∑ i, p.pmf i * f (x i)) - ∑ b, p.probEvent {i | r i = b} * f (m b))
  rw [h1,h2]
  ring

private theorem gap_sum {I : Type*} (P : Finset I) (w : I → ℝ) (h : I → ℝ → ℝ) :
    payoffGap x r p (fun z => ∑ k ∈ P, w k * h k z) =
      ∑ k ∈ P, w k * payoffGap x r p (h k) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp only [sum_empty, gap_const]
  | insert a s ha ih =>
    simp only [sum_insert ha, gap_add, gap_scale, ih]

/-- Call losses computed by the original conditional-mean report. -/
theorem gap_call (K : ℝ) :
    payoffGap x r p (fun z => max 0 (z-K)) = call x p K - compressed x r p K := by
  unfold payoffGap call
  rw [compressed_eq_conditional]

/-- Put-call parity holds for the loss of any finite report, even on null cells. -/
theorem gap_put (K : ℝ) :
    payoffGap x r p (fun z => max (K-z) 0) = call x p K - compressed x r p K := by
  have h : (fun z : ℝ => max (K-z) 0) =
      fun z => max 0 (z-K) + (K + (-1)*z) := by
    funext z
    rcases le_total K z with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h)]
      ring
  rw [h,gap_add,gap_add,gap_const,gap_scale,gap_id,mul_zero,add_zero,add_zero,gap_call]

/-- Absolute distance realizes twice the loss at its strike. -/
theorem gap_abs (K : ℝ) :
    payoffGap x r p (fun z => |z-K|) = 2 * (call x p K - compressed x r p K) := by
  have h : (fun z : ℝ => |z-K|) = fun z => max 0 (z-K) + max (K-z) 0 := by
    funext z
    rcases le_total K z with e | e
    · rw [abs_of_nonneg (sub_nonneg.mpr e),max_eq_right (sub_nonneg.mpr e),
        max_eq_right (sub_nonpos.mpr e),add_zero]
    · rw [abs_of_nonpos (sub_nonpos.mpr e),max_eq_left (sub_nonpos.mpr e),
        max_eq_left (sub_nonneg.mpr e),zero_add]
      ring
  rw [h,gap_add,gap_call,gap_put]
  ring

/-- The conditional-mean report never increases the value of a call. -/
theorem call_nonnegative (K : ℝ) :
    0 ≤ call x p K - compressed x r p K := by
  obtain ⟨d,hd⟩ := (loss_isLeast x r p K).1
  rw [← hd]
  apply sum_nonneg
  intro i _
  apply mul_nonneg (p.nonneg i)
  unfold regret
  split
  · linarith only [le_max_right (0 : ℝ) (x i-K)]
  · linarith only [le_max_left (0 : ℝ) (x i-K)]

private theorem gap_congr (f g : ℝ → ℝ) (hX : ∀ i, f (x i) = g (x i))
    (hY : ∀ b, f ((p.conditionalOnOrSelf {i | r i = b}).expect x) =
      g ((p.conditionalOnOrSelf {i | r i = b}).expect x)) :
    payoffGap x r p f = payoffGap x r p g := by
  unfold payoffGap
  rw [show (fun i => f (x i)) = (fun i => g (x i)) from funext hX]
  congr 1
  exact sum_congr rfl fun b _ => by rw [hY b]

/-- An arbitrary convex one-Lipschitz payoff loses at most twice a uniform
call error budget. No restriction on the shape of the report is needed. -/
theorem transfer (E : ℝ) (h : ∀ K, call x p K - compressed x r p K ≤ E)
    (f : ℝ → ℝ) (hc : ConvexOn ℝ Set.univ f) (hlip : OneLipschitz f) :
    0 ≤ payoffGap x r p f ∧ payoffGap x r p f ≤ 2*E := by
  classical
  let m : B → ℝ := fun b => (p.conditionalOnOrSelf {i | r i = b}).expect x
  let P : Finset ℝ := insert 0 (univ.image x ∪ univ.image m)
  have hp : P.Nonempty := ⟨0,mem_insert_self _ _⟩
  have hx i : x i ∈ P := mem_insert_of_mem
    (mem_union.mpr (Or.inl (mem_image_of_mem _ (mem_univ i))))
  have hm b : m b ∈ P := mem_insert_of_mem
    (mem_union.mpr (Or.inr (mem_image_of_mem _ (mem_univ b))))
  obtain ⟨a,c,w,hw,hW,hrep⟩ := bounded_hinges f hc hlip P hp
  have eq : payoffGap x r p f =
      ∑ k ∈ P, w k * (call x p k - compressed x r p k) := by
    have hrep' := gap_congr x r p f
      (fun z => c + a*z + ∑ k ∈ P, w k * max (k-z) 0)
      (fun i => hrep _ (hx i)) (fun b => hrep _ (hm b))
    rw [hrep',gap_add,gap_add,gap_const,gap_scale,gap_id,mul_zero,zero_add,zero_add,
      gap_sum]
    exact sum_congr rfl fun k _ => by rw [gap_put]
  rw [eq]
  have hE := (call_nonnegative x r p 0).trans (h 0)
  refine ⟨sum_nonneg fun k _ => mul_nonneg (hw k) (call_nonnegative x r p k),?_⟩
  calc
    _ ≤ ∑ k ∈ P, w k * E := sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h k) (hw k)
    _ = (∑ k ∈ P, w k) * E := (sum_mul _ _ _).symm
    _ ≤ 2*E := mul_le_mul_of_nonneg_right hW hE

theorem abs_convex (K : ℝ) : ConvexOn ℝ Set.univ (fun z : ℝ => |z-K|) := by
  refine ⟨convex_univ,?_⟩
  intro u _ v _ a b ha hb hab
  simp only [smul_eq_mul]
  have e : a*u+b*v-K = a*(u-K)+b*(v-K) := by
    calc
      _ = a*u+b*v-(a+b)*K := by rw [hab,one_mul]
      _ = _ := by ring
  rw [e]
  calc
    _ ≤ |a*(u-K)| + |b*(v-K)| := abs_add_le _ _
    _ = _ := by rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]

theorem abs_lipschitz (K : ℝ) : OneLipschitz (fun z : ℝ => |z-K|) := by
  intro u v
  have h1 := abs_add_le (u-v) (v-K)
  have h2 := abs_add_le (v-u) (u-K)
  rw [show (u-v)+(v-K) = u-K by ring] at h1
  rw [show (v-u)+(u-K) = v-K by ring,abs_sub_comm v u] at h2
  exact abs_le.mpr ⟨by linarith only [h2],by linarith only [h1]⟩

/-- Exactly the same report meets every convex one-Lipschitz payoff budget
of 2E iff it meets every call budget of E. -/
theorem budget_iff (E : ℝ) :
    (∀ K, call x p K - compressed x r p K ≤ E) ↔
      ∀ f : ℝ → ℝ, ConvexOn ℝ Set.univ f → OneLipschitz f →
        payoffGap x r p f ≤ 2*E := by
  constructor
  · intro h f hc hl
    exact (transfer x r p E h f hc hl).2
  · intro h K
    have e := h (fun z => |z-K|) (abs_convex K) (abs_lipschitz K)
    rw [gap_abs] at e
    linarith only [e]

/-- The fixed-law interval solver attains its exact worst convex one-Lipschitz
payoff error, with the absolute-distance payoff at its certified strike. -/
theorem solver_attains [DecidableEq S] (states : List S) (cover : ∀ i, i ∈ states) (k : ℕ) :
    let a := IntervalDP.solve x p states k
    (∀ f : ℝ → ℝ, ConvexOn ℝ Set.univ f → OneLipschitz f →
      payoffGap x a.report p f ≤ 2*a.value) ∧
      payoffGap x a.report p (fun z => |z-a.strike|) = 2*a.value := by
  let a := IntervalDP.solve x p states k
  obtain ⟨_,h,e⟩ := IntervalDP.attained x p states cover k
  refine ⟨(budget_iff x a.report p a.value).mp h,?_⟩
  rw [gap_abs,e]

open scoped goldenRatio

/-- The sharp golden-ratio approximation lifts to the whole convex
one-Lipschitz payoff class when the competing report respects ties. -/
theorem solver_phi [DecidableEq S] (states : List S) (cover : ∀ i, i ∈ states) (k : ℕ)
    (size : Fintype.card B ≤ k + 1) (tie : ∀ i j, x i = x j → r i = r j)
    {E : ℝ} (h : ∀ f : ℝ → ℝ, ConvexOn ℝ Set.univ f → OneLipschitz f →
      payoffGap x r p f ≤ E) :
    2*(IntervalDP.solve x p states k).value ≤ φ * E := by
  have hcall := (budget_iff x r p (E/2)).mpr (fun f hc hl => by
    simpa only [show 2*(E/2) = E by ring] using h f hc hl)
  have hh := IntervalDP.approx x p r states cover k size tie hcall
  linarith only [hh]

/-- A signed sum of call hinges prices exactly by summing signed call losses.
The affine term cancels under the mass- and mean-preserving report. -/
theorem signed_hinge_gap {I : Type*} (P : Finset I) (w k : I → ℝ) (a c : ℝ) :
    payoffGap x r p (fun z => c + a * z + ∑ j ∈ P, w j * max 0 (z - k j)) =
      ∑ j ∈ P, w j * (call x p (k j) - compressed x r p (k j)) := by
  rw [gap_add,gap_add,gap_const,gap_scale,gap_id,mul_zero,zero_add,zero_add,gap_sum]
  exact sum_congr rfl fun j _ => by rw [gap_call]

/-- The signed decomposition need only hold on actual prices and report
conditional means; no global piecewise-linear extension is required. -/
theorem signed_hinge_gap_on {I : Type*} (P : Finset I) (w k : I → ℝ) (a c : ℝ)
    (f : ℝ → ℝ)
    (hX : ∀ i, f (x i) = c + a * x i + ∑ j ∈ P, w j * max 0 (x i - k j))
    (hY : ∀ b,
      let z := (p.conditionalOnOrSelf {i | r i = b}).expect x
      f z = c + a * z + ∑ j ∈ P, w j * max 0 (z - k j)) :
    payoffGap x r p f =
      ∑ j ∈ P, w j * (call x p (k j) - compressed x r p (k j)) := by
  rw [gap_congr x r p f (fun z => c + a * z +
    ∑ j ∈ P, w j * max 0 (z - k j)) hX hY]
  exact signed_hinge_gap x r p P w k a c

/-! A four-state control: Lipschitz continuity alone is insufficient. -/
namespace Nonconvex

def price (i : Fin 4) : ℝ :=
  if i = 0 then 0 else if i = 1 then 2 else if i = 2 then 4 else 6

def report (i : Fin 4) : Bool := decide (i = 2 ∨ i = 3)

def law : FinDist (Fin 4) :=
  ⟨fun _ => 1/4, by intro; norm_num, by norm_num [Fin.sum_univ_four]⟩

def payoff (z : ℝ) : ℝ := min |z-1| |z-5|

theorem lipschitz : OneLipschitz payoff := by
  have ub (u v : ℝ) : payoff u ≤ payoff v + |u-v| := by
    unfold payoff
    rcases le_total |v-1| |v-5| with h | h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (by linarith only [(abs_le.mp (abs_lipschitz 1 u v)).2])
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans (by linarith only [(abs_le.mp (abs_lipschitz 5 u v)).2])
  intro u v
  have h1 := ub u v
  have h2 := ub v u
  rw [abs_sub_comm v u] at h2
  exact abs_le.mpr ⟨by linarith only [h2],by linarith only [h1]⟩

private theorem mass (b : Bool) : law.probEvent {i | report i = b} = 1/2 := by
  rw [FinDist.probEvent_eq_sum_ite]
  cases b <;> norm_num [law,report,Fin.sum_univ_four] <;>
    change (1 : ℝ)/4 + 1/4 = 1/2 <;> norm_num

private theorem mean (b : Bool) :
    (law.conditionalOnOrSelf {i | report i = b}).expect price = if b then 5 else 1 := by
  have h := law.probEvent_smul_expect_conditionalOnOrSelf {i | report i = b} price
  rw [mass,smul_eq_mul] at h
  have hval : law.expect (fun i => if i ∈ {j | report j = b} then price i else 0) =
      if b then 5/2 else 1/2 := by
    simp only [FinDist.expect,FinDist.pmf,law,smul_eq_mul]
    cases b <;> norm_num [report,price,Fin.sum_univ_four]
  rw [hval] at h
  cases b <;> norm_num at h ⊢ <;> linarith only [h]

set_option maxHeartbeats 2000000 in
-- Resolve finitely many signs of the four payoffs and two net values.
theorem call_bound (K : ℝ) : call price law K - compressed price report law K ≤ 1/4 := by
  simp only [call,compressed,FinDist.expect,FinDist.pmf,law,smul_eq_mul]
  norm_num [price,report,Fin.sum_univ_four,Fintype.univ_bool,sum_filter]
  simp only [max_def]
  split_ifs <;> linarith

theorem call_peak : call price law 1 - compressed price report law 1 = 1/4 := by
  simp only [call,compressed,FinDist.expect,FinDist.pmf,law,smul_eq_mul]
  norm_num [price,report,Fin.sum_univ_four,Fintype.univ_bool,sum_filter,max_def]

theorem gap_exact : payoffGap price report law payoff = 1 := by
  unfold payoffGap
  simp_rw [mass,mean]
  simp only [FinDist.expect,FinDist.pmf,law,smul_eq_mul]
  norm_num [price,payoff,Fin.sum_univ_four,Fintype.univ_bool,min_def]

theorem counterexample :
    OneLipschitz payoff ∧
    (∀ K, call price law K - compressed price report law K ≤ 1/4) ∧
    2*(1/4 : ℝ) < payoffGap price report law payoff := by
  exact ⟨lipschitz,call_bound,by rw [gap_exact]; norm_num⟩

end Nonconvex

end MathEconLib.Examples.CompressedCall.ConvexPayoff
