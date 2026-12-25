/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Welfare.InformationConstrainedRepair
public import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Linear-size comparison certificates for sorted earnings

For the group-constrained repair model, adjusted net income must be monotone in earnings
and constant across each block of tied earnings. Consecutive comparisons and reverse
comparisons for adjacent ties suffice. This preserves the entire feasible set and hence
the same componentwise least payment and expected budget, not just feasibility.
-/

public section
namespace MathEconLib.Probability.FinDist.Examples.InformationRepair

/-- Consecutive sorted comparisons suffice for every earnings comparison,
provided tied consecutive points also satisfy the reverse inequality. -/
theorem all_comparisons_iff_adjacent {n : ℕ} (earn adj : Fin (n + 1) → ℝ)
    (hs : Monotone earn) :
    (∀ i j, earn i ≤ earn j → adj i ≤ adj j) ↔
    ∀ k : Fin n, adj k.castSucc ≤ adj k.succ ∧
      (earn k.castSucc = earn k.succ → adj k.succ ≤ adj k.castSucc) := by
  constructor
  · intro h k
    refine ⟨h _ _ (hs k.castSucc_lt_succ.le),?_⟩
    intro he
    exact h _ _ he.ge
  · intro h
    let R : Fin (n + 1) → Fin (n + 1) → Prop := fun i j ↦
      earn i ≤ earn j ∧ adj i ≤ adj j ∧ (earn i = earn j → adj j ≤ adj i)
    let _ : IsTrans (Fin (n + 1)) R := ⟨fun i j k hij hjk ↦ by
      refine ⟨hij.1.trans hjk.1,hij.2.1.trans hjk.2.1,?_⟩
      intro he
      have h₁ : earn i = earn j := le_antisymm hij.1 (hjk.1.trans (le_of_eq he.symm))
      have h₂ : earn j = earn k := h₁.symm.trans he
      exact (hjk.2.2 h₂).trans (hij.2.2 h₁)⟩
    have hc : ∀ i j : Fin (n + 1), i < j → R i j := by
      apply (Fin.liftFun_iff_succ R (f := fun i ↦ i)).2
      intro k
      exact ⟨hs k.castSucc_lt_succ.le,(h k).1,(h k).2⟩
    intro i j hij
    rcases lt_trichotomy i j with hlt|he|hgt
    · exact (hc i j hlt).2.1
    · subst j
      exact le_rfl
    · exact (hc j i hgt).2.2 (le_antisymm (hs hgt.le) hij)

/-- The exact group repair feasible set is preserved by the sparse sorted certificate. -/
theorem feasible_iff_adjacent {n : ℕ} {G : Type*} (label : Fin (n + 1) → G)
    (earn net : Fin (n + 1) → ℝ) (line rate : ℝ) (pay : G → ℝ)
    (hs : Monotone earn) :
    Feasible label earn net line rate pay ↔
      (∀ g, 0 ≤ pay g) ∧ (∀ i, line ≤ net i + pay (label i)) ∧
      (∀ k : Fin n,
        net k.castSucc + pay (label k.castSucc) + rate*(earn k.succ-earn k.castSucc) ≤
          net k.succ + pay (label k.succ) ∧
        (earn k.castSucc = earn k.succ →
          net k.succ + pay (label k.succ) ≤ net k.castSucc + pay (label k.castSucc))) := by
  let adj := fun i ↦ net i + pay (label i) - rate*earn i
  constructor
  · intro h
    refine ⟨h.1,h.2.1,?_⟩
    have ha : ∀ i j, earn i ≤ earn j → adj i ≤ adj j := by
      intro i j hij
      dsimp [adj]
      linarith only [h.2.2 i j hij]
    have hv := (all_comparisons_iff_adjacent earn adj hs).1 ha
    intro k
    refine ⟨?_,?_⟩
    · have hh := (hv k).1
      dsimp [adj] at hh
      linarith only [hh]
    · intro he
      have hh := (hv k).2 he
      dsimp [adj] at hh
      rw [he] at hh
      linarith only [hh]
  · rintro ⟨h0,hf,hk⟩
    refine ⟨h0,hf,?_⟩
    have ha : ∀ k : Fin n, adj k.castSucc ≤ adj k.succ ∧
        (earn k.castSucc = earn k.succ → adj k.succ ≤ adj k.castSucc) := by
      intro k
      refine ⟨?_,?_⟩
      · dsimp [adj]
        linarith only [(hk k).1]
      · intro he
        dsimp [adj]
        rw [he]
        linarith only [(hk k).2 he]
    intro i j hij
    have hh := (all_comparisons_iff_adjacent earn adj hs).2 ha i j hij
    dsimp [adj] at hh
    linarith only [hh]

/-- Dropping the reverse edge on a tied pair gives a false comparison certificate. -/
example : (∀ k : Fin 1, (k.castSucc.val : ℝ) ≤ (k.succ.val : ℝ)) ∧
    ¬ (∀ i j : Fin 2, (0:ℝ) ≤ 0 → (i.val:ℝ) ≤ j.val) := by
  constructor
  · intro k
    exact_mod_cast (show k.castSucc.val ≤ k.succ.val from k.castSucc_lt_succ.le)
  · intro h
    have hh := h 1 0 (by norm_num)
    norm_num at hh


/-- A balanced collection of household comparisons cancels all group payments.
The witness can represent a cycle with repeated labels or comparisons, indexed by positions. -/
theorem comparison_cycle_budget_independent {I G K : Type*} (label : I → G)
    (earn net : I → ℝ) (line rate : ℝ) (pay : G → ℝ)
    (s t : K → I) (C : Finset K)
    (hC : ∀ k ∈ C, earn (s k) ≤ earn (t k))
    (balanced : ∀ p : G → ℝ,
      (∑ k ∈ C, p (label (s k))) = ∑ k ∈ C, p (label (t k)))
    (hp : Feasible label earn net line rate pay) :
    rate*(∑ k ∈ C, (earn (t k)-earn (s k))) ≤
      ∑ k ∈ C, (net (t k)-net (s k)) := by
  have h := Finset.sum_le_sum (fun k hk ↦ hp.2.2 (s k) (t k) (hC k hk))
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at h
  simp only [Finset.sum_sub_distrib] at h ⊢
  linarith only [h,balanced pay]

/-- Positive gross span certificates bound every enforceable retention rate. -/
theorem comparison_cycle_rate_le {I G K : Type*} (label : I → G)
    (earn net : I → ℝ) (line rate : ℝ) (pay : G → ℝ)
    (s t : K → I) (C : Finset K)
    (hC : ∀ k ∈ C, earn (s k) ≤ earn (t k))
    (balanced : ∀ p : G → ℝ,
      (∑ k ∈ C, p (label (s k))) = ∑ k ∈ C, p (label (t k)))
    (hspan : 0 < ∑ k ∈ C, (earn (t k)-earn (s k)))
    (hp : Feasible label earn net line rate pay) :
    rate ≤ (∑ k ∈ C, (net (t k)-net (s k))) /
      (∑ k ∈ C, (earn (t k)-earn (s k))) :=
  (le_div_iff₀ hspan).2
    (comparison_cycle_budget_independent label earn net line rate pay s t C hC balanced hp)

/-- A zero-span negative-net comparison cycle precludes every rate and every budget. -/
theorem comparison_zero_span_infeasible {I G K : Type*} (label : I → G)
    (earn net : I → ℝ) (line rate : ℝ) (s t : K → I) (C : Finset K)
    (hC : ∀ k ∈ C, earn (s k) ≤ earn (t k))
    (balanced : ∀ p : G → ℝ,
      (∑ k ∈ C, p (label (s k))) = ∑ k ∈ C, p (label (t k)))
    (hspan : (∑ k ∈ C, (earn (t k)-earn (s k))) = 0)
    (hnet : (∑ k ∈ C, (net (t k)-net (s k))) < 0) :
    ¬ ∃ pay, Feasible label earn net line rate pay := by
  rintro ⟨pay,hp⟩
  have h := comparison_cycle_budget_independent label earn net line rate pay s t C hC balanced hp
  rw [hspan,mul_zero] at h
  exact (not_lt_of_ge h) hnet

/-- A decrease in the required marginal retention rate preserves feasibility. -/
theorem feasible_rate_antitone {I G : Type*} (label : I → G)
    (earn net : I → ℝ) (line r r' : ℝ) (pay : G → ℝ)
    (hr : r ≤ r') (hp : Feasible label earn net line r' pay) :
    Feasible label earn net line r pay := by
  refine ⟨hp.1, hp.2.1, ?_⟩
  intro i j hij
  have hmul := mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hij)
  linarith only [hp.2.2 i j hij, hmul]

/-- A balanced cycle provides the upper jaw; a payment at that exact rate
provides the lower jaw. No budget can permit a larger rate. -/
theorem exact_rate_ceiling_of_cycle {I G K : Type*} (label : I → G)
    (earn net : I → ℝ) (line r : ℝ)
    (s t : K → I) (C : Finset K)
    (hC : ∀ k ∈ C, earn (s k) ≤ earn (t k))
    (balanced : ∀ p : G → ℝ,
      (∑ k ∈ C, p (label (s k))) = ∑ k ∈ C, p (label (t k)))
    (hspan : 0 < ∑ k ∈ C, (earn (t k) - earn (s k)))
    (hattain : ∃ pay, Feasible label earn net line
      ((∑ k ∈ C, (net (t k) - net (s k))) /
        (∑ k ∈ C, (earn (t k) - earn (s k)))) pay) :
    (∃ pay, Feasible label earn net line r pay) ↔
      r ≤ (∑ k ∈ C, (net (t k) - net (s k))) /
        (∑ k ∈ C, (earn (t k) - earn (s k))) := by
  constructor
  · rintro ⟨pay, hp⟩
    exact comparison_cycle_rate_le label earn net line r pay s t C hC balanced hspan hp
  · intro hr
    obtain ⟨pay, hp⟩ := hattain
    exact ⟨pay, feasible_rate_antitone label earn net line r _ pay hr hp⟩

/-- At a feasible payment, one tight reason per group suffices to prove
minimality. A natural-number rank prevents circular tight explanations. -/
def TightPaymentCertificate {I G : Type*} (label : I → G)
    (earn net : I → ℝ) (line rate : ℝ) (pay : G → ℝ) (rank : G → ℕ) : Prop :=
  ∀ g, pay g = 0 ∨
    (∃ i, label i = g ∧ net i + pay g = line) ∨
    ∃ i j, label j = g ∧ earn i ≤ earn j ∧ rank (label i) < rank g ∧
      net i + pay (label i) + rate * (earn j - earn i) = net j + pay g

/-- Soundness of the ranked tight-predecessor certificate, independent
of how it was computed and without any finite path enumeration. -/
theorem tightPaymentCertificate_le {I G : Type*} (label : I → G)
    (earn net : I → ℝ) (line rate : ℝ) (pay q : G → ℝ) (rank : G → ℕ)
    (hc : TightPaymentCertificate label earn net line rate pay rank)
    (hq : Feasible label earn net line rate q) : pay ≤ q := by
  have H : ∀ n : ℕ, ∀ g : G, rank g = n → pay g ≤ q g := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro g hg
      rcases hc g with hz | ⟨i, hi, he⟩ | ⟨i, j, hj, hord, hrank, he⟩
      · rw [hz]
        exact hq.1 g
      · have hf := hq.2.1 i
        rw [hi] at hf
        linarith only [he, hf]
      · have hrank' : rank (label i) < n := hrank.trans_le (le_of_eq hg)
        have hpre := ih (rank (label i)) hrank' (label i) rfl
        have hg' := hq.2.2 i j hord
        rw [hj] at hg'
        linarith only [hpre, he, hg']
  exact fun g ↦ H (rank g) g rfl

/-- A feasible payment and a compact ranked certificate determine the
exact budget threshold for every finite population distribution. -/
theorem budget_feasible_iff_tightPayment {I G : Type*} [Fintype I] (d : FinDist I)
    (label : I → G) (earn net : I → ℝ) (line rate budget : ℝ)
    (pay : G → ℝ) (rank : G → ℕ)
    (hp : Feasible label earn net line rate pay)
    (hc : TightPaymentCertificate label earn net line rate pay rank) :
    (∃ q, Feasible label earn net line rate q ∧
      d.expect (fun i ↦ q (label i)) ≤ budget) ↔
    d.expect (fun i ↦ pay (label i)) ≤ budget := by
  constructor
  · rintro ⟨q, hq, hb⟩
    exact (d.expect_mono _ _
      (fun i ↦ tightPaymentCertificate_le label earn net line rate pay q rank hc hq
        (label i))).trans hb
  · intro hb
    exact ⟨pay, hp, hb⟩

/-- Two groups, equal initial net income, and unit retention: a zero-root
payment and one tight predecessor give the least payment (0,1). -/
theorem two_group_tight_payment :
    Feasible (fun i : Fin 2 ↦ i) (fun i ↦ (i.val : ℝ)) (fun _ ↦ 0) 0 1
      (fun i ↦ (i.val : ℝ)) ∧
    TightPaymentCertificate (fun i : Fin 2 ↦ i) (fun i ↦ (i.val : ℝ))
      (fun _ ↦ 0) 0 1 (fun i ↦ (i.val : ℝ)) (fun i ↦ i.val) := by
  constructor
  · refine ⟨fun i ↦ Nat.cast_nonneg _, fun i ↦ by positivity, ?_⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at *
  · intro g
    fin_cases g
    · exact Or.inl (by norm_num)
    · exact Or.inr (Or.inr ⟨0, 1, rfl, by norm_num, by decide, by norm_num⟩)

/-- Three-label red control: the six ordered households have labels
A,B,B,C,C,A and net incomes 1,0,3,2,5,4. -/
def threeCycleLabel (i : Fin 6) : Fin 3 :=
  if i = 0 ∨ i = 5 then 0 else if i = 1 ∨ i = 2 then 1 else 2

def threeCycleNet (i : Fin 6) : ℤ :=
  if i = 0 then 1 else if i = 1 then 0 else if i = 2 then 3
  else if i = 3 then 2 else if i = 4 then 5 else 4

/-- Every same-label comparison and every two-edge label cycle is
nonnegative, but longer cycles can still obstruct feasibility. -/
theorem three_cycle_pair_control :
    (∀ i j : Fin 6, i ≤ j → threeCycleLabel i = threeCycleLabel j →
      threeCycleNet i ≤ threeCycleNet j) ∧
    (∀ i j k l : Fin 6, i ≤ j → k ≤ l →
      threeCycleLabel i = threeCycleLabel l → threeCycleLabel j = threeCycleLabel k →
      0 ≤ threeCycleNet j - threeCycleNet i + threeCycleNet l - threeCycleNet k) := by
  decide +kernel

/-- The actual repair requirements fail at zero retention, regardless of
budget, even though both smaller-cycle checks above pass. -/
theorem three_cycle_rate_zero_infeasible :
    ¬ ∃ pay : Fin 3 → ℝ, Feasible threeCycleLabel (fun i ↦ (i.val : ℝ))
      (fun i ↦ (threeCycleNet i : ℝ)) 0 0 pay := by
  rintro ⟨pay, h⟩
  have hAB := h.2.2 0 1 (by norm_num)
  have hBC := h.2.2 2 3 (by norm_num)
  have hCA := h.2.2 4 5 (by norm_num)
  norm_num [threeCycleLabel, threeCycleNet] at hAB hBC hCA
  linarith only [hAB, hBC, hCA]

private theorem finite_positive_floor {A : Type*} [Finite A] (f : A → ℝ)
    (hf : ∀ a, 0 < f a) : ∃ ε : ℝ, 0 < ε ∧ ∀ a, ε ≤ f a := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let f' : Option A → ℝ := fun a ↦ a.elim 1 f
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ f'
    ⟨none, Finset.mem_univ _⟩
  refine ⟨f' i, ?_, fun a ↦ hi (some a) (Finset.mem_univ _)⟩
  cases i with
  | none => exact zero_lt_one
  | some a => exact hf a

private def tightReachIn {G : Type*} (root : G → Prop) (edge : G → G → Prop) :
    ℕ → G → Prop
  | 0, g => root g
  | n + 1, g => tightReachIn root edge n g ∨
      ∃ u, tightReachIn root edge n u ∧ edge u g

/-- Completeness of the ranked tight-payment certificate. For a finite
population and finite label set, a least feasible payment cannot have a
group disconnected from every tight floor or zero-payment root:
one could otherwise lower all unreachable payments together. -/
theorem exists_tightPaymentCertificate_of_least {I G : Type*} [Finite I] [Finite G]
    (label : I → G) (earn net : I → ℝ) (line rate : ℝ) (pay : G → ℝ)
    (hp : Feasible label earn net line rate pay)
    (hleast : ∀ q, Feasible label earn net line rate q → pay ≤ q) :
    ∃ rank, TightPaymentCertificate label earn net line rate pay rank := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  let _ : Fintype G := Fintype.ofFinite G
  let root : G → Prop := fun g ↦ pay g = 0 ∨ ∃ i, label i = g ∧ net i + pay g = line
  let edge : G → G → Prop := fun u v ↦ ∃ i j, label i = u ∧ label j = v ∧
    earn i ≤ earn j ∧ net i + pay u + rate * (earn j - earn i) = net j + pay v
  let R : G → Prop := fun g ↦ ∃ n, tightReachIn root edge n g
  have hroot (g : G) (h : root g) : R g := ⟨0, h⟩
  have hstep (u v : G) (hu : R u) (he : edge u v) : R v := by
    obtain ⟨n, hn⟩ := hu
    exact ⟨n + 1, Or.inr ⟨u, hn, he⟩⟩
  have hgpos (g : G) (hg : ¬ R g) : 0 < pay g := by
    apply lt_of_le_of_ne (hp.1 g)
    intro he
    exact hg (hroot g (Or.inl he.symm))
  have hfpos (i : I) (hi : ¬ R (label i)) : 0 < net i + pay (label i) - line := by
    apply sub_pos.mpr
    apply lt_of_le_of_ne (hp.2.1 i)
    intro he
    exact hi (hroot (label i) (Or.inr ⟨i, rfl, he.symm⟩))
  have hepos (i j : I) (hij : earn i ≤ earn j) (hi : R (label i))
      (hj : ¬ R (label j)) :
      0 < net j + pay (label j) -
        (net i + pay (label i) + rate * (earn j - earn i)) := by
    apply sub_pos.mpr
    apply lt_of_le_of_ne (hp.2.2 i j hij)
    intro he
    exact hj (hstep (label i) (label j) hi ⟨i, j, rfl, rfl, hij, he⟩)
  have hall : ∀ g, R g := by
    by_contra hn
    obtain ⟨g, hg⟩ := not_forall.mp hn
    let slack : G ⊕ (I ⊕ (I × I)) → ℝ
      | .inl v => if R v then 1 else pay v
      | .inr (.inl i) => if R (label i) then 1 else net i + pay (label i) - line
      | .inr (.inr ij) =>
        if earn ij.1 ≤ earn ij.2 ∧ R (label ij.1) ∧ ¬ R (label ij.2) then
          net ij.2 + pay (label ij.2) -
            (net ij.1 + pay (label ij.1) + rate * (earn ij.2 - earn ij.1))
        else 1
    have hslack : ∀ z, 0 < slack z := by
      intro z
      rcases z with v | z
      · by_cases hv : R v
        · simp [slack, hv]
        · simpa [slack, hv] using hgpos v hv
      · rcases z with i | ⟨i, j⟩
        · by_cases hi : R (label i)
          · simp [slack, hi]
          · simpa [slack, hi] using hfpos i hi
        · by_cases h : earn i ≤ earn j ∧ R (label i) ∧ ¬ R (label j)
          · simpa [slack, h] using hepos i j h.1 h.2.1 h.2.2
          · simp [slack, h]
    obtain ⟨ε, hε, hmin⟩ := finite_positive_floor slack hslack
    have hpay (v : G) (hv : ¬ R v) : ε ≤ pay v := by
      simpa [slack, hv] using hmin (.inl v)
    have hfloor (i : I) (hi : ¬ R (label i)) :
        ε ≤ net i + pay (label i) - line := by
      simpa [slack, hi] using hmin (.inr (.inl i))
    have hcompare (i j : I) (hij : earn i ≤ earn j) (hi : R (label i))
        (hj : ¬ R (label j)) :
        ε ≤ net j + pay (label j) -
          (net i + pay (label i) + rate * (earn j - earn i)) := by
      have hh : earn i ≤ earn j ∧ R (label i) ∧ ¬ R (label j) := ⟨hij, hi, hj⟩
      simpa [slack, hh] using hmin (.inr (.inr (i, j)))
    let q : G → ℝ := fun v ↦ if R v then pay v else pay v - ε
    have hq : Feasible label earn net line rate q := by
      refine ⟨?_, ?_, ?_⟩
      · intro v
        by_cases hv : R v
        · simpa [q, hv] using hp.1 v
        · simp only [q, ite_eq_right hv]
          exact sub_nonneg.mpr (hpay v hv)
      · intro i
        by_cases hi : R (label i)
        · simpa [q, hi] using hp.2.1 i
        · simp only [q, ite_eq_right hi]
          linarith only [hfloor i hi]
      · intro i j hij
        have h := hp.2.2 i j hij
        by_cases hi : R (label i) <;> by_cases hj : R (label j)
        · simpa [q, hi, hj] using h
        · simp only [q, ite_eq_left hi, ite_eq_right hj]
          linarith only [hcompare i j hij hi hj]
        · simp only [q, ite_eq_right hi, ite_eq_left hj]
          linarith only [h, hε]
        · simp only [q, ite_eq_right hi, ite_eq_right hj]
          linarith only [h]
    have hh := hleast q hq g
    simp only [q, ite_eq_right hg] at hh
    linarith only [hh, hε]
  let rank : G → ℕ := fun g ↦ Nat.find (hall g)
  refine ⟨rank, ?_⟩
  intro g
  have h := Nat.find_spec (hall g)
  change tightReachIn root edge (rank g) g at h
  cases hr : rank g with
  | zero =>
    rw [hr] at h
    change root g at h
    rcases h with hzero | hfloor
    · exact Or.inl hzero
    · exact Or.inr (Or.inl hfloor)
  | succ n =>
    rw [hr] at h
    change tightReachIn root edge n g ∨
      ∃ u, tightReachIn root edge n u ∧ edge u g at h
    rcases h with hold | ⟨u, hu, he⟩
    · have hmin : rank g ≤ n := Nat.find_min' (hall g) hold
      omega
    · have hmin : rank u ≤ n := Nat.find_min' (hall u) hu
      obtain ⟨i, j, hi, hj, hij, hEq⟩ := he
      refine Or.inr (Or.inr ⟨i, j, hj, hij, ?_, ?_⟩)
      · rw [hi]
        omega
      · simpa only [hi, hj] using hEq

/-- For a feasible payment in a finite economy, ranked tight reasons are
exactly a certificate of global componentwise minimality. -/
theorem least_iff_exists_tightPaymentCertificate {I G : Type*} [Finite I] [Finite G]
    (label : I → G) (earn net : I → ℝ) (line rate : ℝ) (pay : G → ℝ)
    (hp : Feasible label earn net line rate pay) :
    (∀ q, Feasible label earn net line rate q → pay ≤ q) ↔
      ∃ rank, TightPaymentCertificate label earn net line rate pay rank := by
  constructor
  · exact exists_tightPaymentCertificate_of_least label earn net line rate pay hp
  · rintro ⟨rank, hc⟩ q hq
    exact tightPaymentCertificate_le label earn net line rate pay q rank hc hq

end MathEconLib.Probability.FinDist.Examples.InformationRepair
