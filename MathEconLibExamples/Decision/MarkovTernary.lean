/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLibExamples.Decision.MarkovFlow
import Mathlib.Tactic

/-!
# Exact ternary Markov reports

Close the path by its terminal-to-start edge, even for a closed path.
The resulting circulation consists of loops, opposite pairs and at most
one orientation of triangle. The final edge is distinguished by its source.
-/

@[expose] public noncomputable section
namespace MathEconLib.Examples.MarkovFlow.Ternary
open Finset
abbrev V := Fin 3

theorem reaches {M : Table V} {t : V} (b : Balanced M 0 t)
    (A : V → Prop) (c : Closed M A) (h : A 0) : A t := by
  classical
  by_contra nt
  let U := univ.filter A
  have z : ∑ i ∈ U, out M i ≤ ∑ i ∈ U, incoming M i := by
    have eq (i : V) (hi : i ∈ U) : out M i = ∑ j ∈ U, M i j := by
      symm
      apply sum_subset (filter_subset _ _)
      intro j hj e
      by_contra! ne
      exact e (mem_filter.mpr ⟨hj,c i j (mem_filter.mp hi).2 (Nat.pos_of_ne_zero ne)⟩)
    rw [sum_congr rfl eq, sum_comm]
    exact sum_le_sum fun j _ => sum_le_sum_of_subset (filter_subset _ _)
  have e := sum_congr (s₁ := U) rfl (fun i _ => b i)
  simp only [sum_add_distrib,sum_ite_eq'] at e
  have z0 : (0 : V) ∈ U := mem_filter.mpr ⟨mem_univ _,h⟩
  have zt : t ∉ U := fun he => nt (mem_filter.mp he).2
  rw [ite_eq_left z0,ite_eq_right zt] at e
  omega

theorem link_iff {M : Table V} {t : V} (b : Balanced M 0 t) :
    Linked (unitEdge t 0 + M) 0 ↔ Linked M t := by
  constructor
  · intro l A c i ai p
    by_contra nt
    apply nt
    apply reaches b A c
    refine l A ?_ i ai (by rw [row_add]; omega)
    intro u v au e
    have ne : u ≠ t := fun h => nt (h ▸ au)
    exact c u v au (by simpa [unitEdge,ne] using e)
  · intro l A c i ai p
    apply c t 0 _ (by simp [unitEdge])
    by_cases e : i = t
    · exact e ▸ ai
    rw [row_add,ite_eq_right e] at p
    refine l A ?_ i ai (by omega)
    intro u v au e'
    exact c u v au (by simp only [Pi.add_apply]; omega)

structure Code where
  a : ℕ
  b : ℕ
  c : ℕ
  p : ℕ
  q : ℕ
  r : ℕ
  x : ℕ
  y : ℕ

namespace Code
variable (u : Code)

def mat : Table V :=
  ![![u.a,u.p+u.x,u.q+u.y],![u.p+u.y,u.b,u.r+u.x],![u.q+u.x,u.r+u.y,u.c]]

def wt := u.a + u.b + u.c + 2*(u.p+u.q+u.r) + 3*(u.x+u.y)
def normal := u.x = 0 ∨ u.y = 0
def connected := 0 < u.x+u.y ∨
  ((u.p+u.q = 0 → u.r+u.b+u.c = 0) ∧ (u.p+u.r = 0 → u.b = 0) ∧
    (u.q+u.r = 0 → u.c = 0))

theorem mass_eq : mass u.mat = u.wt := by
  simp [mass,out,mat,wt,Fin.sum_univ_succ]
  omega

theorem bal (i : V) : out u.mat i = incoming u.mat i := by
  fin_cases i <;> simp [out,incoming,mat,Fin.sum_univ_succ] <;> omega

theorem link : Linked u.mat 0 ↔ u.connected := by
  constructor
  · intro l
    have h1 := l (fun i => i = 1)
    have h2 := l (fun i => i = 2)
    have h3 := l (fun i => i ≠ 0)
    simp [Closed,Fin.forall_fin_succ,out,mat,Fin.sum_univ_succ] at h1 h2 h3
    unfold connected
    omega
  · intro h A cl i hi p
    by_contra no
    have e01 := cl 1 0
    have e02 := cl 2 0
    have e12 := cl 1 2
    have e21 := cl 2 1
    simp [mat] at e01 e02 e12 e21
    unfold connected at h
    fin_cases i <;> simp [out,mat,Fin.sum_univ_succ] at p hi <;> grind

theorem unique {v : Code} (h : u.normal) (g : v.normal) (e : u.mat = v.mat) : u = v := by
  have f (i j : V) := congrFun (congrFun e i) j
  have a := f 0 0
  have b := f 1 1
  have c := f 2 2
  have p := f 0 1
  have p' := f 1 0
  have q := f 0 2
  have r := f 1 2
  cases u; cases v
  simp [mat,normal] at a b c p p' q r h g
  simp only [Code.mk.injEq]
  omega

theorem exists_code (M : Table V) (h : ∀ i, out M i = incoming M i) :
    ∃ u : Code, u.normal ∧ u.mat = M := by
  let p := min (M 0 1) (M 1 0)
  let x := M 0 1 - p
  let y := M 1 0 - p
  refine ⟨⟨M 0 0,M 1 1,M 2 2,p,M 0 2-y,M 1 2-x,x,y⟩,?_,?_⟩
  · simp only [normal,x,y,p]; omega
  · have a := h 0
    have b := h 1
    simp [out,incoming,Fin.sum_univ_succ] at a b
    funext i j
    fin_cases i <;> fin_cases j <;> simp [mat,x,y,p] <;> omega

def Good (t : V) (n : ℕ) (v : Code) :=
  v.wt = n+1 ∧ v.normal ∧ v.connected ∧ 0 < v.mat t 0

end Code

abbrev GoodPair (n : ℕ) := {p : V × Code // Code.Good p.1 n p.2}

theorem report_equiv (n : ℕ) : Nonempty (GoodPair n ≃ Report (0 : V) n) := by
  have find (P : GoodPair n) : ∃ R : Report (0 : V) n,
      P.val.2.mat = unitEdge P.val.1 0 + R.val := by
    rcases P with ⟨⟨t,u⟩,hw,_,hc,hp⟩
    change 0 < u.mat t 0 at hp
    obtain ⟨M,e⟩ := splitEdge hp
    have b : Balanced M 0 t := by
      intro i
      have h := u.bal i
      rw [e,row_add,col_add] at h
      omega
    have hm := u.mass_eq
    rw [e,mass_add] at hm
    change u.wt = n+1 at hw
    refine ⟨⟨M,by omega,t,b,(link_iff b).mp ?_⟩,e⟩
    rw [← e]
    exact u.link.mpr hc
  choose f hf using find
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩⟩
  · intro P Q e
    have b (R : GoodPair n) (i : V) : out (f R).val i +
        (if i = R.val.1 then 1 else 0) = incoming (f R).val i + (if i = 0 then 1 else 0) := by
      have h := R.val.2.bal i
      rw [hf,row_add,col_add] at h
      omega
    have x := b P P.val.1
    have y := b Q P.val.1
    rw [e] at x
    have he : P.val.1 = Q.val.1 := by
      by_contra h
      simp only [ite_true,ite_eq_right h] at x y
      omega
    apply Subtype.ext
    refine Prod.ext he (Code.unique _ P.property.2.1 Q.property.2.1 ?_)
    rw [hf,hf,e,he]
  · intro R
    obtain ⟨m,t,b,l⟩ := R.property
    obtain ⟨u,h,e⟩ := Code.exists_code (unitEdge t 0 + R.val) (by
      intro i
      rw [row_add,col_add]
      have := b i
      omega)
    have ok : Code.Good t n u := by
      refine ⟨?_,h,u.link.mp ?_,?_⟩
      · rw [← u.mass_eq,e,mass_add,m,add_comm]
      · rw [e]; exact (link_iff b).mpr l
      · rw [e]; simp [unitEdge]
    let P : GoodPair n := ⟨(t,u),ok⟩
    refine ⟨P,Subtype.ext ?_⟩
    exact add_left_cancel ((hf P).symm.trans e)

#check Nat.card_sum
#check Nat.card_congr
#check Set.ncard_congr
#check Set.ncard_union_eq
#check Set.ncard_coe_set_eq
#check Nat.card_coe_set_eq
#check Nat.card_eq_fintype_card
#check Fintype.card_coe
#check Nat.card_eq_one_iff_unique
#check Nat.card_eq_zero_of_isEmpty
#check Set.ncard_eq_toFinset_card
#check Nat.card_eq_card_finite_toFinset
#check Set.Nat.card_coe_set_eq

end MathEconLib.Examples.MarkovFlow.Ternary
