/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLibExamples.Decision.MarkovFlow
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Growth of the minimum Markov alphabet

The free coordinates of a circulation with fixed mass are the entries outside
one distinguished row. An integral packing in these coordinates gives both
the dimension exponent and the limiting density of lattice points.
-/

@[expose] public noncomputable section
namespace MathEconLib.Examples.MarkovFlow
open Finset Filter Topology Asymptotics

variable {S : Type} [Fintype S] [DecidableEq S] {s : S} {n m : ℕ}

def dim (S : Type) [Fintype S] := Fintype.card S * (Fintype.card S - 1)
abbrev Row (s : S) := {i : S // i ≠ s}
abbrev Digits (s : S) (m : ℕ) := Row s → S → Fin m

/-- Integer points in a dilation of the mass-one circulation polytope. -/
abbrev Grid (S : Type) [Fintype S] (n : ℕ) :=
  {M : Table S // mass M = n ∧ ∀ i, out M i = incoming M i}

omit [DecidableEq S] in
theorem cellBound (M : Grid S n) (i j : S) : M.val i j < n + 1 := by
  have r : out M.val i ≤ mass M.val :=
    Finset.single_le_sum (f := out M.val) (by intros; omega) (Finset.mem_univ i)
  have e : M.val i j ≤ out M.val i :=
    Finset.single_le_sum (f := M.val i) (by intros; omega) (Finset.mem_univ j)
  have := M.property.1
  omega

instance gridFinite (S : Type) [Fintype S] (n : ℕ) : Fintype (Grid S n) := by
  classical
  apply Fintype.ofInjective (fun M : Grid S n => fun i j : S =>
    (⟨M.val i j, cellBound M i j⟩ : Fin (n+1)))
  intro M N h
  apply Subtype.ext
  funext i j
  exact congrArg Fin.val (congrFun (congrFun h i) j)

def gridCount (S : Type) [Fintype S] (n : ℕ) := Fintype.card (Grid S n)

omit [DecidableEq S] in
theorem sameTerm {f g : S → ℕ} (a : S) (h : ∑ i, f i = ∑ i, g i)
    (e : ∀ i, i ≠ a → f i = g i) : f a = g a := by
  classical
  have q : ∑ i ∈ univ.erase a, f i = ∑ i ∈ univ.erase a, g i :=
    sum_congr rfl fun i hi => e i (mem_erase.mp hi).1
  rw [← add_sum_erase _ f (mem_univ a), ← add_sum_erase _ g (mem_univ a), q] at h
  omega

omit [DecidableEq S] in
theorem grid_ext (s : S) (M N : Grid S n)
    (h : ∀ i, i ≠ s → ∀ j, M.val i j = N.val i j) : M = N := by
  classical
  have rows : ∀ i, out M.val i = out N.val i := by
    have aux (i : S) (hi : i ≠ s) : out M.val i = out N.val i :=
      sum_congr rfl fun j _ => h i hi j
    intro i
    by_cases e : i = s
    · subst i
      exact sameTerm s (M.property.1.trans N.property.1.symm) aux
    · exact aux i e
  apply Subtype.ext
  funext i j
  by_cases e : i = s
  · subst i
    have eq : incoming M.val j = incoming N.val j := by
      rw [← M.property.2,← N.property.2,rows]
    exact sameTerm (f := fun u => M.val u j) (g := fun u => N.val u j)
      s eq (fun u hu => h u hu j)
  · exact h i e j

theorem digits_card (s : S) (m : ℕ) : Fintype.card (Digits s m) = m ^ dim S := by
  have h : Fintype.card (Row s) = Fintype.card S - 1 := by
    simp [Row, Fintype.card_subtype_compl (fun i => i = s)]
  simp only [Digits,Fintype.card_fun,Fintype.card_fin,h,← pow_mul,dim]

omit [DecidableEq S] in
theorem gridUpper (s : S) (n : ℕ) : gridCount S n ≤ (n + 1) ^ dim S := by
  classical
  rw [← digits_card s]
  let f : Grid S n → Digits s (n+1) := fun M i j => ⟨M.val i.val j,cellBound M i.val j⟩
  apply Fintype.card_le_of_injective f
  intro M N e
  exact grid_ext s M N fun i hi j => congrArg Fin.val (congrFun (congrFun e ⟨i,hi⟩) j)

theorem closeUpper (s : S) (n : ℕ) :
    alphabet s n ≤ Fintype.card S * gridCount S (n+1) := by
  choose t ht using fun R : Report s n => R.property.2
  let close (R : Report s n) : Grid S (n+1) :=
    ⟨unitEdge (t R) s + R.val, by rw [mass_add,R.property.1,add_comm],by
      intro i
      rw [row_add,col_add]
      have e := (ht R).1 i
      omega⟩
  rw [alphabet_eq,gridCount,← Fintype.card_prod]
  apply Fintype.card_le_of_injective (fun R => (t R,close R))
  intro R Q h
  obtain ⟨e,f⟩ := Prod.mk.inj h
  have g : unitEdge (t R) s + R.val = unitEdge (t Q) s + Q.val := congrArg Subtype.val f
  rw [e] at g
  exact Subtype.ext (add_left_cancel g)

/-- Embed all circulations using a positive background to force connectivity.
Slack goes into the distinguished self-loop. -/
theorem openLower (s : S) (n N : ℕ)
    (h : n + Fintype.card S * Fintype.card S + 1 ≤ N) :
    Fintype.card S * gridCount S n ≤ alphabet s N := by
  let z := N - (n + Fintype.card S * Fintype.card S + 1)
  let base (M : Grid S n) : Table S := fun i j =>
    M.val i j + 1 + (if i = s then if j = s then z else 0 else 0)
  have row (M : Grid S n) (i : S) : out (base M) i =
      out M.val i + Fintype.card S + (if i = s then z else 0) := by
    by_cases hi : i = s <;> simp [base,out,sum_add_distrib,hi]
  have col (M : Grid S n) (i : S) : incoming (base M) i =
      incoming M.val i + Fintype.card S + (if i = s then z else 0) := by
    simp [base,incoming,sum_add_distrib]
  have ok (t : S) (M : Grid S n) : Feasible s N (unitEdge s t + base M) := by
    constructor
    · have e : mass (base M) = mass M.val + Fintype.card S * Fintype.card S + z := by
        simp [mass,row,sum_add_distrib]
      rw [mass_add,e,M.property.1]
      unfold z
      omega
    · refine ⟨t,transfer.mpr ?_,?_⟩
      · intro i
        rw [row,col,M.property.2]
      · intro A c i ai _
        exact c i t ai (by simp only [Pi.add_apply,base]; omega)
  let f (p : S × Grid S n) : Report s N :=
    ⟨unitEdge s p.1 + base p.2,ok p.1 p.2⟩
  rw [alphabet_eq,gridCount,← Fintype.card_prod]
  apply Fintype.card_le_of_injective f
  rintro ⟨t,M⟩ ⟨u,L⟩ e
  have eq : unitEdge s t + base M = unitEdge s u + base L := congrArg Subtype.val e
  have b (v : S) (Q : Grid S n) : Balanced (unitEdge s v + base Q) s v := by
    apply transfer.mpr
    intro i
    rw [row,col,Q.property.2]
  have ht := b t M t
  rw [eq] at ht
  have hu := b u L t
  have tu : t = u := by
    by_contra ne
    simp only [ite_true,ite_eq_right ne] at ht hu
    omega
  subst u
  have eb := add_left_cancel eq
  have ml : M = L := by
    apply Subtype.ext
    funext i j
    have := congrFun (congrFun eb i) j
    simp only [base] at this
    omega
  rw [ml]

/-- The digits sit in the non-root rows. Complete each unit i → j by
s → i and j → s. The additional last-column entries are triangular. -/
def raw (D : Digits s m) : Table S := fun i j =>
  if hi : i ≠ s then (D ⟨i,hi⟩ j).val else 0

def cycles (D : Digits s m) : Table S := fun i j =>
  raw D i j + (if j = s then incoming (raw D) i else 0) +
    (if i = s then out (raw D) j else 0)

omit [DecidableEq S] in
theorem total_in (M : Table S) : ∑ i, incoming M i = mass M := by
  unfold incoming mass out
  rw [sum_comm]

theorem cycles_row (D : Digits s m) (i : S) : out (cycles D) i =
    out (raw D) i + incoming (raw D) i + (if i = s then mass (raw D) else 0) := by
  by_cases hi : i = s <;> simp [cycles,out,sum_add_distrib,hi,mass]

theorem cycles_col (D : Digits s m) (i : S) : incoming (cycles D) i =
    incoming (raw D) i + (if i = s then mass (raw D) else 0) + out (raw D) i := by
  by_cases hi : i = s <;> simp [cycles, incoming,sum_add_distrib,hi,← total_in]

theorem cycles_mass (D : Digits s m) : mass (cycles D) = 3 * mass (raw D) := by
  unfold mass at *
  simp only [cycles_row,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,total_in]
  unfold mass
  omega

def cost (S : Type) [Fintype S] := 3 * (Fintype.card S * Fintype.card S) + 1

theorem digit_bound (D : Digits s m) : mass (cycles D) ≤ cost S * m := by
  have h : mass (raw D) ≤ ∑ _i : S, ∑ _j : S, m := by
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    unfold raw
    split
    · exact Nat.le_of_lt (Fin.isLt _)
    · omega
  rw [cycles_mass]
  simp only [sum_const,card_univ,smul_eq_mul] at h
  unfold cost
  calc
    _ ≤ 3 * (Fintype.card S * (Fintype.card S * m)) := by omega
    _ ≤ _ := by
      rw [add_mul]
      apply le_trans _ (Nat.le_add_right _ _)
      exact le_of_eq (by ring)

def pack (N : ℕ) (M : Grid S n) (D : Digits s m) : Table S := fun i j =>
  m * M.val i j + cycles D i j +
    (if i = s then if j = s then N - (m * n + mass (cycles D)) else 0 else 0)

theorem pack_grid (N : ℕ) (h : m * (n + cost S) ≤ N) (M : Grid S n) (D : Digits s m) :
    mass (pack N M D) = N ∧ ∀ i, out (pack N M D) i = incoming (pack N M D) i := by
  let z := N - (m * n + mass (cycles D))
  have row (i : S) : out (pack N M D) i =
      m * out M.val i + out (cycles D) i + (if i = s then z else 0) := by
    by_cases hi : i = s <;> simp [out,pack,sum_add_distrib,hi,← mul_sum,z]
  have col (i : S) : incoming (pack N M D) i =
      m * incoming M.val i + incoming (cycles D) i + (if i = s then z else 0) := by
    simp [incoming,pack,sum_add_distrib,← mul_sum,z]
  constructor
  · have e : mass (pack N M D) = m * mass M.val + mass (cycles D) + z := by
      simp [mass,row,sum_add_distrib,← mul_sum]
    rw [e,M.property.1]
    have b := digit_bound D
    rw [mul_add,mul_comm m (cost S)] at h
    unfold z
    omega
  · intro i
    rw [row,col,M.property.2,cycles_row,cycles_col]
    omega

theorem recoverDigit {a b c d : ℕ} (u : b < m) (v : d < m)
    (e : m * a + b = m * c + d) : a = c ∧ b = d := by
  have f (x y : ℕ) (p : y < m) : (m * x + y) / m = x := by
    rw [Nat.mul_add_div (by omega : 0 < m),Nat.div_eq_of_lt p,add_zero]
  have eq := congrArg (fun z => z / m) e
  change (m*a+b)/m = (m*c+d)/m at eq
  rw [f a b u,f c d v] at eq
  subst c
  exact ⟨rfl,Nat.add_left_cancel e⟩

theorem pack_injective (s : S) (N : ℕ) :
    Function.Injective (fun p : Grid S n × Digits s m => pack N p.1 p.2) := by
  rintro ⟨M,D⟩ ⟨L,E⟩ h
  have eq (i : Row s) (j : S) :
      m * M.val i.val j + ((D i j).val + if j = s then incoming (raw D) i.val else 0) =
      m * L.val i.val j + ((E i j).val + if j = s then incoming (raw E) i.val else 0) := by
    have e := congrFun (congrFun (show pack N M D = pack N L E from h) i.val) j
    simpa [pack,cycles,raw,i.property] using e
  have col (i : Row s) : incoming (raw D) i.val = incoming (raw E) i.val := by
    apply sum_congr rfl
    intro r _
    by_cases hr : r = s
    · simp [raw,hr]
    · let a : Row s := ⟨r,hr⟩
      have e := eq a i.val
      simp only [ite_eq_right i.property,add_zero] at e
      simpa [raw,hr,a] using (recoverDigit (D a i.val).isLt (E a i.val).isLt e).2
  have both (i : Row s) (j : S) :
      M.val i.val j = L.val i.val j ∧ (D i j).val = (E i j).val := by
    apply recoverDigit (D i j).isLt (E i j).isLt
    have e := eq i j
    rw [col i,← add_assoc,← add_assoc] at e
    exact Nat.add_right_cancel e
  exact Prod.ext (grid_ext s M L fun i hi j => (both ⟨i,hi⟩ j).1)
    (funext fun i => funext fun j => Fin.ext (both i j).2)

omit [DecidableEq S] in
/-- A scaled circulation and an independent digit for every free coordinate
fit in a dilation with a fixed additive overhead before scaling. -/
theorem packing (s : S) (n m N : ℕ) (h : m * (n + cost S) ≤ N) :
    gridCount S n * m ^ dim S ≤ gridCount S N := by
  classical
  rw [← digits_card s,gridCount,← Fintype.card_prod]
  let f : Grid S n × Digits s m → Grid S N := fun p =>
    ⟨pack N p.1 p.2,pack_grid N h p.1 p.2⟩
  apply Fintype.card_le_of_injective f
  intro p q e
  exact pack_injective s N (congrArg Subtype.val e)

/-- A packed grid density with a constant shift to absorb the boundary cost. -/
def density (S : Type) [Fintype S] (n : ℕ) : ℝ :=
  (gridCount S n : ℝ) / ((n + cost S : ℕ) : ℝ) ^ dim S

/-- Lattice volume as a supremum. The theorem `grid_limit` identifies it with
the limiting normalized count of all integral circulations. In the chart
omitting row s, each omitted off-diagonal cell (s,j) is the sum of row j
minus the known part of column j. The mass fixes the remaining diagonal.
Thus the chart and inverse preserve the integer lattice. -/
def volume (S : Type) [Fintype S] : ℝ := sSup (Set.range (density S))

omit [DecidableEq S] in
theorem density_le (s : S) (n : ℕ) : density S n ≤ volume S := by
  apply le_csSup _ (Set.mem_range_self n)
  refine ⟨1,?_⟩
  rintro _ ⟨m,rfl⟩
  have h : gridCount S m ≤ (m + cost S) ^ dim S :=
    (gridUpper s m).trans (Nat.pow_le_pow_left (by unfold cost; omega) _)
  have p : 0 < m + cost S := by unfold cost; omega
  unfold density
  rw [div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast h

omit [DecidableEq S] in
theorem volume_pos (s : S) : 0 < volume S := by
  apply lt_of_lt_of_le _ (density_le s 0)
  have z : Nonempty (Grid S 0) := ⟨⟨0,by simp [mass,out],by simp [out,incoming]⟩⟩
  have h : 0 < gridCount S 0 := Fintype.card_pos_iff.mpr z
  have c : 0 < cost S := by unfold cost; omega
  unfold density
  positivity

omit [DecidableEq S] in
/-- Squeeze an observable between a constant multiple of two translates
of the circulation count. This covers both the grid and the report alphabet. -/
theorem shifted_limit (s : S) (f : ℕ → ℕ) (k a b : ℕ) (hk : 0 < k)
    (lo : ∀ n N, n + a ≤ N → k * gridCount S n ≤ f N)
    (hi : ∀ N, f N ≤ k * gridCount S (N + b)) :
    Tendsto (fun N : ℕ => (f N : ℝ) / (N : ℝ) ^ dim S) atTop
      (𝓝 ((k : ℝ) * volume S)) := by
  have small (c : ℝ) : Tendsto (fun N : ℕ => c / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply tendsto_order.2
  constructor
  · intro r hr
    have hkr : r / (k : ℝ) < volume S := by
      rw [div_lt_iff₀ (by positivity),mul_comm (volume S)]
      exact hr
    obtain ⟨_,⟨n,rfl⟩,hn⟩ := exists_lt_of_lt_csSup (Set.range_nonempty (density S)) hkr
    let q := n + cost S
    have qp : 0 < q := by unfold q cost; omega
    have hlim : Tendsto (fun N : ℕ => (k : ℝ) * density S n *
        (1 - ((a : ℝ) + q) / (N : ℝ)) ^ dim S) atTop (𝓝 ((k : ℝ) * density S n)) := by
      simpa using (tendsto_const_nhds (x := (k : ℝ) * density S n)).mul
        ((tendsto_const_nhds (x := (1:ℝ))).sub (small ((a:ℝ) + q)) |>.pow (dim S))
    rw [div_lt_iff₀ (by positivity),mul_comm (density S n)] at hn
    filter_upwards [hlim.eventually (Ioi_mem_nhds hn),eventually_ge_atTop (a+q)] with N hN h
    apply hN.trans_le
    let m := (N-a) / q
    have mh : m * q + a ≤ N := by
      have := Nat.div_mul_le_self (N-a) q
      unfold m
      omega
    have rem : N ≤ a + q + q*m := by
      have := Nat.div_add_mod (N-a) q
      have := Nat.mod_lt (N-a) qp
      unfold m
      omega
    have bound : k * (gridCount S n * m ^ dim S) ≤ f N :=
      (Nat.mul_le_mul_left k (packing s n m (m*q) le_rfl)).trans (lo _ _ mh)
    have pn : 0 < N := by omega
    have hh : (a:ℝ) + q ≤ N := by exact_mod_cast h
    have rr : (N:ℝ) ≤ a + (q:ℝ) + q * (m:ℝ) := by exact_mod_cast rem
    have cm : (1 - ((a:ℝ)+q)/(N:ℝ)) / q ≤ (m:ℝ)/N := by
      field_simp
      linarith
    have nn : 0 ≤ (1 - ((a:ℝ)+q)/(N:ℝ)) / q :=
      div_nonneg (sub_nonneg.mpr ((div_le_one (by positivity)).mpr hh)) (by positivity)
    calc
      _ = (k:ℝ) * gridCount S n * ((1 - ((a:ℝ)+q)/(N:ℝ)) / q) ^ dim S := by
        unfold density
        rw [div_pow]
        unfold q
        ring
      _ ≤ (k:ℝ) * gridCount S n * ((m:ℝ)/N) ^ dim S :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nn cm _) (by positivity)
      _ ≤ _ := by
        rw [div_pow,← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ (by positivity)
        rw [mul_assoc]
        exact_mod_cast bound
  · intro r hr
    have hlim : Tendsto (fun N : ℕ => (k : ℝ) * volume S *
        (1 + ((b : ℝ) + cost S) / (N : ℝ)) ^ dim S) atTop (𝓝 ((k : ℝ) * volume S)) := by
      simpa using (tendsto_const_nhds (x := (k : ℝ) * volume S)).mul
        ((tendsto_const_nhds (x := (1:ℝ))).add (small ((b:ℝ) + cost S)) |>.pow (dim S))
    filter_upwards [hlim.eventually (Iio_mem_nhds hr),eventually_gt_atTop 0] with N hN pn
    apply lt_of_le_of_lt _ hN
    have p : 0 < N + b + cost S := by omega
    have e := density_le s (N+b)
    unfold density at e
    rw [div_le_iff₀ (by positivity)] at e
    calc
      _ ≤ (k:ℝ) * (volume S * ((↑(N+b+cost S : ℕ) : ℝ) ^ dim S)) / (N:ℝ) ^ dim S := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact le_trans (by exact_mod_cast hi N : (f N:ℝ) ≤ (k:ℝ) * gridCount S (N+b))
          (mul_le_mul_of_nonneg_left e (by positivity))
      _ = _ := by
        rw [← mul_assoc, mul_div_assoc,← div_pow]
        push_cast
        have e' : ((N:ℝ)+b+cost S)/N = 1 + ((b:ℝ)+cost S)/N := by field_simp; ring
        rw [e']

omit [DecidableEq S] in
theorem grid_limit (s : S) :
    Tendsto (fun n : ℕ => (gridCount S n : ℝ) / (n : ℝ) ^ dim S) atTop (𝓝 (volume S)) := by
  classical
  have h := shifted_limit s (gridCount S) 1 0 0 (by decide) (by
    intro n N e
    have hn : n ≤ N := by omega
    let add (M : Grid S n) : Grid S N :=
      ⟨fun i j => M.val i j + (if i = s then if j = s then N - n else 0 else 0),by
        have row (i : S) : out (fun i j => M.val i j +
            (if i = s then if j = s then N - n else 0 else 0)) i =
            out M.val i + (if i = s then N-n else 0) := by
          by_cases hi : i = s <;> simp [out,sum_add_distrib,hi]
        unfold mass
        simp only [row,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
        change mass M.val + (N-n) = N
        rw [M.property.1]; omega, by
        intro i
        have b := M.property.2 i
        unfold out incoming at *
        by_cases hi : i = s <;> simp [sum_add_distrib,hi] at b ⊢ <;> omega⟩
    rw [one_mul]
    apply Fintype.card_le_of_injective add
    intro x y eq
    apply grid_ext s
    intro i hi j
    have := congrFun (congrFun (congrArg Subtype.val eq) i) j
    simpa [add,hi] using this) (by simp)
  simpa using h

/-- Each terminal contributes the full circulation volume to first order. -/
theorem leading (s : S) :
    Tendsto (fun n : ℕ => (alphabet s n : ℝ) / (n : ℝ) ^ dim S) atTop
      (𝓝 ((Fintype.card S : ℝ) * volume S)) := by
  let : Nonempty S := ⟨s⟩
  exact shifted_limit s (alphabet s) (Fintype.card S)
    (Fintype.card S * Fintype.card S + 1) 1 Fintype.card_pos
    (fun n N h => openLower s n N (by omega)) (closeUpper s)

/-- Sharp growth of the least lossless alphabet at fixed state space. -/
theorem growth (s : S) :
    (fun n : ℕ => (alphabet s n : ℝ)) =Θ[atTop]
      (fun n : ℕ => (n : ℝ) ^ (Fintype.card S * (Fintype.card S - 1))) := by
  let : Nonempty S := ⟨s⟩
  let c := (Fintype.card S : ℝ) * volume S
  have p : 0 < c := mul_pos (by exact_mod_cast Fintype.card_pos (α := S)) (volume_pos s)
  have h := tendsto_order.mp (leading s)
  constructor
  · apply IsBigO.of_bound (c+1)
    filter_upwards [h.2 (c+1) (by change c < c+1; linarith),eventually_gt_atTop 0]
      with n e hn
    simp only [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (alphabet s n : ℝ)),
      abs_of_nonneg (by positivity : 0 ≤ (n:ℝ) ^ (Fintype.card S * (Fintype.card S - 1)))]
    exact ((div_lt_iff₀ (by positivity)).mp e).le
  · apply IsBigO.of_bound (c/2)⁻¹
    filter_upwards [h.1 (c/2) (by change c/2 < c; linarith),eventually_gt_atTop 0]
      with n e hn
    simp only [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (alphabet s n : ℝ)),
      abs_of_nonneg (by positivity : 0 ≤ (n:ℝ) ^ (Fintype.card S * (Fintype.card S - 1)))]
    rw [le_inv_mul_iff₀ (by positivity)]
    exact ((lt_div_iff₀ (by positivity)).mp e).le

end MathEconLib.Examples.MarkovFlow
