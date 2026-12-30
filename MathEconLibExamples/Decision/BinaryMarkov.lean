/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Lossless disclosure of binary Markov signals

An analyst observes a homogeneous binary chain with a known initial state of zero. A report must
allow a decision maker to reconstruct the path distribution under every model
using the same decoder. This also permits any randomized action rule on paths.

Switch bits specify the trajectory. The report records the switch count k and
the number of 11 transitions. For k = 0 only the all-zero path occurs. For
positive k the 11 count ranges from zero to n-k.

`sharp` gives the minimum alphabet even with randomized channels. The two
witnesses are a fair chain and a chain with rows (2,11)/13 and (6,7)/13.

Sufficiency of the transition counts is classical. See T. W. Anderson and
L. A. Goodman (1957), *Statistical inference about Markov chains*, Annals of
Mathematical Statistics 28(1), 89-110, https://doi.org/10.1214/aoms/1177707039.
The example counts the distinct reports and shows that none can be spared.

## Main statements

* `size`: There are 1+n(n+1)/2 reports. `paths` counts the 2^n trajectories.
* `lossless`: One decoder recovers the path law under every model.
* `minimal`: Recovery under the two witnesses already needs that many messages.
* `sharp`: Both directions together.
-/

@[expose] public noncomputable section
open MathEconLib.Probability
namespace MathEconLib.Examples.BinaryMarkov

/-- One bit per transition. True switches state, false stays. Initial state zero. -/
def Path : ℕ → Type
  | 0 => Unit
  | n+1 => Bool × Path n

instance pathFinite : (n : ℕ) → Fintype (Path n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => @instFintypeProd Bool (Path n) _ (pathFinite n)

/-- Numbers of transitions of each type. -/
structure Counts where
  a : ℕ -- 00
  b : ℕ -- 01
  c : ℕ -- 10
  d : ℕ -- 11
  deriving DecidableEq

/-- Transition counts of a trajectory. A switch relabels the states of the remaining path. -/
def count : {n : ℕ} → Path n → Counts
  | 0, _ => ⟨0,0,0,0⟩
  | n+1, (false,x) =>
    let t := count (n := n) x
    ⟨t.a+1,t.b,t.c,t.d⟩
  | n+1, (true,x) =>
    let t := count (n := n) x
    ⟨t.d,t.c+1,t.b,t.a⟩

variable {n : ℕ}

/-- Counts add up to the horizon, and switches alternate beginning with 01. -/
theorem valid (x : Path n) :
    let t := count x
    t.a+t.b+t.c+t.d = n ∧ t.c ≤ t.b ∧ t.b ≤ t.c+1 ∧ (t.b+t.c = 0 → t.d = 0) := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    obtain ⟨s,x⟩ := x
    specialize ih x
    cases s <;> simp only [count] at * <;> omega

/-- Every admissible choice of stays at zero, switches and stays at one occurs. -/
theorem realize (a k d : ℕ) (h : a + k + d = n) (z : k = 0 → d = 0) :
    ∃ x : Path n, (count x).a = a ∧ (count x).b+(count x).c = k ∧ (count x).d = d := by
  induction n generalizing a k d with
  | zero => exact ⟨(), by simp only [count]; omega⟩
  | succ n ih =>
    cases a with
    | succ a =>
      obtain ⟨x,hx⟩ := ih a k d (by omega) z
      exact ⟨(false,x), by simp only [count]; omega⟩
    | zero =>
      obtain ⟨x,hx⟩ := ih d (k-1) 0 (by omega) (by simp)
      exact ⟨(true,x), by simp only [count]; omega⟩

/-- No switch, or a positive number of switches together with a count of 11 transitions. -/
abbrev Report (n : ℕ) := Option (Σ i : Fin n, Fin (n-i.val))

/-- The report sent after observing a trajectory. -/
def report (x : Path n) : Report n :=
  if h : (count x).b+(count x).c = 0 then none else
    some ⟨⟨(count x).b+(count x).c-1, by have := valid x; dsimp only at *; omega⟩,
      ⟨(count x).d, by have := valid x; dsimp only at *; omega⟩⟩

/-- The switch count and the 11 count recorded in a report. -/
def readout : Report n → ℕ × ℕ
  | none => (0,0)
  | some ⟨i,j⟩ => (i.val+1,j.val)

/-- A report records the two counts of its trajectory. -/
theorem read_report (x : Path n) :
    readout (report x) = ((count x).b+(count x).c,(count x).d) := by
  have := valid x
  unfold report
  dsimp only at *
  split <;> simp only [readout, Prod.mk.injEq, and_true] <;> omega

/-- Every report is used. -/
theorem onto : Function.Surjective (report (n := n)) := by
  rintro (_ | ⟨i,j⟩)
  · obtain ⟨x,_,hx,_⟩ := realize (n := n) n 0 0 (by omega) (by simp)
    exact ⟨x, by simp [report,hx]⟩
  · obtain ⟨x,_,hx,hy⟩ := realize (n := n) (n-(i.val+1+j.val)) (i.val+1) j.val
      (by omega) (by omega)
    refine ⟨x, ?_⟩
    have hz : (count x).b+(count x).c ≠ 0 := by omega
    simp only [report,dite_eq_right hz,Option.some.injEq]
    apply Sigma.ext
    · apply Fin.ext; simp [hx]
    · exact Fin.heq_ext_iff (by simp [hx]) |>.mpr hy

/-- The report determines all four transition counts. -/
theorem sufficient (x y : Path n) (h : report x = report y) : count x = count y := by
  have e := congrArg readout h
  rw [read_report, read_report, Prod.mk.injEq] at e
  have hx := valid x
  have hy := valid y
  generalize count x = u, count y = v at *
  cases u; cases v
  simp only [Counts.mk.injEq] at *
  omega

/-- The number of reports. -/
theorem size (n : ℕ) : Fintype.card (Report n) = 1+n*(n+1)/2 := by
  have aux (m : ℕ) : 2*(∑ i : Fin m, (m-i.val)) = m*(m+1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.add_sub_add_right, mul_add, ih]
      ring
  simp only [Report,Fintype.card_option,Fintype.card_sigma,Fintype.card_fin]
  have := aux n
  omega

example : Fintype.card (Report 20) = 211 := by rw [size]

/-- Probabilities of staying, conditional on states 0 and 1. -/
structure Model where
  /-- Probability of staying at zero. -/
  p : ℝ
  /-- Probability of staying at one. -/
  q : ℝ
  hp : p ∈ Set.Icc (0 : ℝ) 1
  hq : q ∈ Set.Icc (0 : ℝ) 1

/-- Probability of any one trajectory with the given counts. -/
def weight (m : Model) (t : Counts) :=
  m.p^t.a * (1-m.p)^t.b * (1-m.q)^t.c * m.q^t.d

/-- Trajectory probabilities add up to one. -/
theorem total (m : Model) : ∑ x : Path n, weight m (count x) = 1 := by
  induction n generalizing m with
  | zero => change ∑ _ : Unit, weight m ⟨0,0,0,0⟩ = 1; simp [weight]
  | succ n ih =>
    let r : Model := ⟨m.q,m.p,m.hq,m.hp⟩
    change ∑ x : Bool × Path n, weight m (count (n := n+1) x) = 1
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    have e (x : Path n) : weight m (count (n := n+1) (true,x)) =
        (1-m.p)*weight r (count x) := by simp [weight,count,r,pow_succ]; ring
    have f (x : Path n) : weight m (count (n := n+1) (false,x)) =
        m.p*weight m (count x) := by simp [weight,count,pow_succ]; ring
    simp only [e,f,← Finset.mul_sum,ih]
    ring

/-- The path law of a model. -/
def law (m : Model) (n : ℕ) : FinDist (Path n) :=
  ⟨fun x => weight m (count x), fun x => by
    have := m.hp.1
    have := m.hq.1
    have := sub_nonneg.mpr m.hp.2
    have := sub_nonneg.mpr m.hq.2
    unfold weight
    positivity, total m⟩

/-- The fair chain. All trajectories have the same mass. -/
def fair : Model := ⟨1/2,1/2,by constructor <;> norm_num,by constructor <;> norm_num⟩
/-- A chain whose trajectory masses separate all transition counts. -/
def probe : Model := ⟨2/13,7/13,by constructor <;> norm_num,by constructor <;> norm_num⟩

/-- The fair chain is uniform on trajectories. -/
theorem fair_mass (x : Path n) : (law fair n).pmf x = (1/2:ℝ)^n := by
  change weight fair (count x) = _
  norm_num [weight,fair,show (1:ℝ)-1/2=1/2 by norm_num,← pow_add,(valid x).1]

/-- The numerator of a trajectory probability under `probe`. -/
def code (t : Counts) : ℕ := 2^t.a * 11^t.b * (2*3)^t.c * 7^t.d

/-- Trajectory masses under `probe` are the codes over a common denominator. -/
theorem probe_mass (x : Path n) : (law probe n).pmf x = (code (count x) : ℝ)/13^n := by
  change weight probe (count x) = _
  simp only [weight,probe,show (1:ℝ)-2/13=11/13 by norm_num,
    show (1:ℝ)-7/13=2*3/13 by norm_num,div_pow,div_mul_div_comm,← pow_add,(valid x).1,code]
  push_cast
  norm_num

/-- Unique factorization recovers the counts from the code. -/
theorem unique_code {u v : Counts} (h : code u = code v) : u = v := by
  have e (p : ℕ) := congrArg (fun a : ℕ => a.factorization p) h
  simp (disch := positivity) only [code,Nat.factorization_mul,
    Nat.factorization_pow,(by decide : Nat.Prime 2).factorization,
    (by decide : Nat.Prime 3).factorization,(by decide : Nat.Prime 7).factorization,
    (by decide : Nat.Prime 11).factorization,Finsupp.add_apply,Finsupp.smul_apply,
    Finsupp.single_apply,smul_eq_mul] at e
  have a := e 2
  have b := e 11
  have c := e 3
  have d := e 7
  cases u; cases v
  norm_num at a b c d ⊢
  omega

open FinDist

variable {B : Type} [Fintype B]

/-- The deterministic channel sending the report. -/
def encode (x : Path n) : FinDist (Report n) := pure (report x)

/-- Different reports record different pairs of counts. -/
theorem read_injective : Function.Injective (readout (n := n)) := by
  rintro (_ | ⟨i,j⟩) (_ | ⟨k,l⟩) h
  · rfl
  · simp [readout] at h
  · simp [readout] at h
  simp only [readout, Prod.mk.injEq, Nat.add_right_cancel_iff] at h
  simp only [Option.some.injEq, Sigma.mk.injEq]
  have e : i = k := Fin.ext h.1
  subst k
  rw [Fin.ext h.2]
  exact ⟨rfl,HEq.rfl⟩

/-- Trajectories consistent with a report. -/
def fiber (r : Report n) := Finset.univ.filter (fun x : Path n => report x = r)

/-- The decoder never faces an empty set of trajectories. -/
theorem positive (r : Report n) : 0 < ((fiber r).card : ℝ) := by
  obtain ⟨x,h⟩ := onto r
  exact_mod_cast Finset.card_pos.mpr (show (fiber r).Nonempty from ⟨x,by simp [fiber,h]⟩)

/-- Draw uniformly among the consistent trajectories. The rule does not depend on the model. -/
def decode (r : Report n) : FinDist (Path n) :=
  ⟨fun y => if report y = r then 1 / ((fiber r).card : ℝ) else 0,
   fun y => by dsimp only; split <;> positivity, by
    rw [← Finset.sum_filter]
    change ∑ _ ∈ fiber r, (1:ℝ) / (fiber r).card = 1
    rw [Finset.sum_const,nsmul_eq_mul,mul_one_div,div_self (positive r).ne']⟩

/-- Encoding and then decoding returns the path law of the model. -/
def Recovers (E : Path n → FinDist B) (D : B → FinDist (Path n)) (m : Model) : Prop :=
  finMixture (finMixture (law m n) E) D = law m n

/-- One decoder recovers the path law of every model, including boundary models. -/
theorem lossless (m : Model) : Recovers (n := n) encode decode m := by
  unfold Recovers
  rw [finMixture_assoc]
  apply FinDist.ext
  intro y
  simp only [encode,finMixture_pure_left,finMixture_pmf]
  change ∑ x : Path n, weight m (count x) *
    (if report y = report x then 1 / ((fiber (report x)).card : ℝ) else 0) = weight m (count y)
  simp only [mul_ite,mul_zero,eq_comm (a := report y)]
  rw [← Finset.sum_filter]
  change ∑ x ∈ fiber (report y), _ = _
  calc
    _ = ∑ _ ∈ fiber (report y), weight m (count y) * (1 / ((fiber (report y)).card : ℝ)) := by
      apply Finset.sum_congr rfl
      intro x hx
      have h := (Finset.mem_filter.mp hx).2
      rw [sufficient x y h, h]
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      have := positive (report y)
      field_simp

/-- A kernel fixing the uniform law and another law can only move between
points of equal mass under the latter. Sum the squared mass changes. -/
theorem rigid {X : Type} [Fintype X] (K : X → FinDist X) (p : FinDist X)
    (col : ∀ y, ∑ x, (K x).pmf y = 1) (fixp : finMixture p K = p)
    (x y : X) (edge : 0 < (K x).pmf y) : p.pmf x = p.pmf y := by
  let L (i j : X) := (K i).pmf j * (p.pmf i - p.pmf j)^2
  have nn (i j : X) : 0 ≤ L i j := mul_nonneg ((K i).nonneg j) (sq_nonneg _)
  have step (j : X) : ∑ i, L i j =
      (∑ i, p.pmf i ^ 2 * (K i).pmf j) - p.pmf j ^ 2 := by
    have hp := congrArg (fun d : FinDist X => d.pmf j) fixp
    change ∑ i, p.pmf i * (K i).pmf j = p.pmf j at hp
    calc
      _ = ∑ i, (p.pmf i ^ 2 * (K i).pmf j -
          p.pmf i * (K i).pmf j * (2*p.pmf j) + (K i).pmf j * p.pmf j ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        unfold L
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,
          ← Finset.sum_mul,hp,col]
        ring
  have zero : ∑ j, ∑ i, L i j = 0 := by
    simp only [step,Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,FinDist.sum_one,mul_one,sub_self]
  have z := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    Finset.sum_nonneg (fun i _ => nn i j))).mp zero y (Finset.mem_univ y)
  have w := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => nn i y)).mp z x (Finset.mem_univ x)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp w).resolve_left edge.ne'))

/-- Recovery under the fair chain and `probe` alone already needs this many messages. -/
theorem minimal (E : Path n → FinDist B) (D : B → FinDist (Path n))
    (f : Recovers E D fair) (g : Recovers E D probe) :
    1+n*(n+1)/2 ≤ Fintype.card B := by
  unfold Recovers at f g
  rw [finMixture_assoc] at f g
  let K (x : Path n) := finMixture (E x) D
  have col (y : Path n) : ∑ x, (K x).pmf y = 1 := by
    have h := congrArg (fun d : FinDist (Path n) => d.pmf y) f
    change ∑ x, (law fair n).pmf x * (K x).pmf y = (law fair n).pmf y at h
    simp only [fair_mass,← Finset.mul_sum] at h
    exact mul_left_cancel₀ (by positivity : (1/2:ℝ)^n ≠ 0) (h.trans (mul_one _).symm)
  have same (x : Path n) (b : B) (y : Path n) (u : 0 < (E x).pmf b)
      (v : 0 < (D b).pmf y) : report x = report y := by
    have edge : 0 < (K x).pmf y := by
      apply Finset.sum_pos' (fun i _ => mul_nonneg ((E x).nonneg i) ((D i).nonneg y))
      exact ⟨b,Finset.mem_univ _,mul_pos u v⟩
    have eq := rigid K _ col g x y edge
    rw [probe_mass,probe_mass,div_left_inj₀ (by positivity)] at eq
    have he := unique_code (Nat.cast_injective (R := ℝ) eq)
    apply read_injective
    rw [read_report,read_report,he]
  choose rep hr using (onto (n := n))
  choose send hs using fun r => (E (rep r)).exists_pmf_pos
  rw [← size]
  apply Fintype.card_le_of_injective send
  intro r s h
  obtain ⟨y,hy⟩ := (D (send s)).exists_pmf_pos
  exact (hr r).symm.trans ((same _ _ y (hs r) (h.symm ▸ hy)).trans
    ((same _ _ y (hs s) hy).symm.trans (hr s)))

/-- The number of trajectories. -/
theorem paths (n : ℕ) : Fintype.card (Path n) = 2^n := by
  induction n with
  | zero => change Fintype.card Unit = 2^0; simp
  | succ n ih =>
    change Fintype.card (Bool × Path n) = _
    rw [Fintype.card_prod, Fintype.card_bool, ih, pow_succ, mul_comm]

/-- The report is lossless for every model, and no lossless channel uses fewer messages. Two
models suffice to force the bound. -/
theorem sharp (n : ℕ) :
    (∀ m, Recovers (n := n) encode decode m) ∧
    Fintype.card (Report n) = 1+n*(n+1)/2 ∧
    ∀ (Y : Type) [Fintype Y] (E : Path n → FinDist Y) (D : Y → FinDist (Path n)),
      Recovers E D fair → Recovers E D probe → Fintype.card (Report n) ≤ Fintype.card Y := by
  refine ⟨lossless,size n,?_⟩
  intro Y inst E D h g
  rw [size]
  exact minimal E D h g

example : Fintype.card (Path 20) = 1048576 ∧ Fintype.card (Report 20) = 211 := by
  rw [paths,size]
  decide

end MathEconLib.Examples.BinaryMarkov
