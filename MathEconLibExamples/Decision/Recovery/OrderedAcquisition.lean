/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLibExamples.Decision.Recovery.AcquisitionGap

/-!
# Adaptive acquisition under a single unknown ordered prior

Layer uncertainty concerns terminal stakes. The public experiment law and
the fees do not vary by layer. Nature chooses a prior before the private
random draw. The same prior is used throughout the experiment.
-/

@[expose] public section
open MathEconLib.Probability
namespace Recovery.Acquisition

variable {X J Y A L T : Type} [Fintype L]

/-- A fixed prior commutes with evaluation of any contingent tree. -/
theorem evaluate [Fintype Y] (M : Market X J Y) (u : L → X → A → ℝ)
    (p : FinDist L) (n : ℕ) (x : X) (t : Plan J Y A n) :
    p.expect (fun l => run M (u l) n x t) =
      run M (fun z a => p.expect (fun l => u l z a)) n x t := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change A ⊕ (J × (Y → Plan J Y A n)) at t
    rcases t with a | ⟨j,k⟩
    · rfl
    · simp only [run, FinDist.expect_const_add]
      rw [OrderedDesign.swap p (M.law x j)
        (fun l y => run M (u l) n (M.step x j y) (k y))]
      simp only [ih]

variable [Preorder L]

/-- A finite lottery enforces the upper bound. One feasible prior enforces
the lower bound against every pure plan, hence against every lottery. -/
def Saddle (C : T → L → ℝ) (v : ℝ) : Prop :=
  (∃ (K : Type) (_inst : Fintype K) (q : FinDist K) (t : K → T),
    ∀ p : FinDist L, Antitone p.pmf → q.expect (fun i => p.expect (C (t i))) ≤ v) ∧
  ∃ p : FinDist L, Antitone p.pmf ∧ ∀ t, v ≤ p.expect (C t)

def Worst (B : FinDist L → ℝ) (v : ℝ) : Prop :=
  (∀ p : FinDist L, Antitone p.pmf → B p ≤ v) ∧
    ∃ p : FinDist L, Antitone p.pmf ∧ B p = v

theorem dual [Nonempty L] [Finite T] [Nonempty T] (C : T → L → ℝ)
    (B : FinDist L → ℝ)
    (h : ∀ p : FinDist L, IsLeast (Set.range (fun t => p.expect (C t))) (B p)) :
    ∃ v, Saddle C v ∧ Worst B v := by
  classical
  let := Fintype.ofFinite T
  obtain ⟨q, r, v, hr, hu, hl, _⟩ := OrderedDesign.fixed C
  have hi (p : FinDist L) (hp : Antitone p.pmf) : B p ≤ v :=
    (OrderedDesign.lower q (fun t => p.expect (C t)) (B p)
      (fun t => (h p).2 ⟨t,rfl⟩)).trans (hu p hp)
  refine ⟨v, ⟨⟨T, inferInstance, q, id, hu⟩, ⟨_, hr, hl⟩⟩, hi, _, hr, ?_⟩
  obtain ⟨t, ht⟩ := (h (OrderedDesign.blend r)).1
  exact le_antisymm (hi _ hr) ((hl t).trans ht.le)

variable [Fintype Y] [Finite A] [Nonempty A] [Finite J]
variable (M : Market X J Y) (u : L → X → A → ℝ)

noncomputable def average (p : FinDist L) (x : X) (a : A) := p.expect fun l => u l x a

/-- Fixed purchases with unrestricted contingent terminal decisions. -/
abbrev Static (J Y A : Type) (n : ℕ) :=
  {t : Plan J Y A n // ∃ s : Script J n, Follows n t s}

variable [Nonempty L]

theorem adaptive_saddle (n : ℕ) (x : X) :
    ∃ v, Saddle (fun t l => run M (u l) n x t) v ∧
      Worst (fun p => value M (average u p) n x) v := by
  apply dual
  intro p
  simp only [evaluate]
  exact ⟨attain M _ n x, by rintro _ ⟨t,rfl⟩; exact lower M _ n x t⟩

theorem fixed_saddle (n : ℕ) (x : X) :
    ∃ v, Saddle (fun (t : Static J Y A n) l => run M (u l) n x t.val) v ∧
      Worst (fun p => fixedValue M (average u p) n x) v := by
  obtain ⟨t, ht, _⟩ := decode M (u (Classical.arbitrary L)) n x (empty J n)
  let : Nonempty (Static J Y A n) := ⟨⟨t, _, ht⟩⟩
  apply dual
  intro p
  simp only [evaluate]
  let f := average u p
  obtain ⟨a, ha, he⟩ := decode M f n x (arg (committed M f n x))
  refine ⟨⟨⟨a, _, ha⟩, he⟩, ?_⟩
  rintro _ ⟨⟨b, s, hs⟩,rfl⟩
  exact (arg_le (committed M f n x) s).trans (decode_le M f n x s b hs)


omit [Nonempty L] in
/-- At a worst prior for fixed purchases the robust gain is the minimum
script waste less the slack of the adaptive guarantee at that same prior. -/
theorem robust_gap (n : ℕ) (x : X) {v w : ℝ}
    (ha : Worst (fun p => value M (average u p) n x) v)
    (hs : Worst (fun p => fixedValue M (average u p) n x) w) :
    0 ≤ w - v ∧ ∃ p : FinDist L, Antitone p.pmf ∧
      value M (average u p) n x ≤ v ∧
      IsLeast (Set.range (waste M (average u p) n x))
        ((w - v) + (v - value M (average u p) n x)) := by
  constructor
  · obtain ⟨p, hp, he⟩ := ha.2
    obtain ⟨⟨s, hh⟩, _⟩ := adaptivity M (average u p) n x
    have hv := waste_nonneg M (average u p) n x s
    dsimp only at he
    rw [hh, he] at hv
    exact hv.trans (sub_le_sub (hs.1 p hp) le_rfl)
  · obtain ⟨p, hp, he⟩ := hs.2
    refine ⟨p, hp, ha.1 p hp, ?_⟩
    rw [sub_add_sub_cancel, ← he]
    exact adaptivity M (average u p) n x

omit [Nonempty L] in
/-- Early stopping is robustly optimal exactly when a least favorable
stopping prior also rules out every first purchase with optimal continuation.
The planner may need to mix terminal actions. -/
theorem robust_stop_iff (n : ℕ) (x : X) {v b : ℝ}
    (ha : Worst (fun p => value M (average u p) (n + 1) x) v)
    (hb : Worst (fun p => stop (average u p) x) b) :
    v = b ↔ ∃ p : FinDist L, Antitone p.pmf ∧ stop (average u p) x = b ∧
      ∀ j, b - (M.law x j).expect
        (fun y => value M (average u p) n (M.step x j y)) ≤ M.fee x j := by
  obtain ⟨r, hr, he⟩ := ha.2
  have hi := stop_bound M (average u r) (n + 1) x
  have hu := hb.1 r hr
  dsimp only at he hu
  rw [he] at hi
  constructor
  · intro h
    have ht := le_antisymm hu (h ▸ hi : b ≤ stop (average u r) x)
    refine ⟨r, hr, ht, ?_⟩
    rw [← ht]
    exact (stop_iff M (average u r) n x).mp (he.trans (h.trans ht.symm))
  · rintro ⟨p,hp,hs,h⟩
    rw [← hs] at h
    have ht := (stop_iff M (average u p) n x).mpr h
    exact le_antisymm (hi.trans hu) ((ht.trans hs).symm.le.trans (ha.1 p hp))

theorem immediate_saddle (x : X) :
    ∃ b, Saddle (fun a l => u l x a) b ∧ Worst (fun p => stop (average u p) x) b := by
  apply dual
  intro p
  refine ⟨⟨arg (average u p x), rfl⟩, ?_⟩
  rintro _ ⟨a,rfl⟩
  exact arg_le (average u p x) a

end Recovery.Acquisition
