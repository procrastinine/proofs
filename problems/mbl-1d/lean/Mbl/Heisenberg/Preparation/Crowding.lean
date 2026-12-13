module

public import Mbl.Heisenberg.Rotation.Preparation
public import Mbl.Heisenberg.Rotation.Probability

/-!
# Classical clusters for two-state spins

If more than 2^r configurations have energies within one small interval,
select a pair differing at a site and keep the larger half of the
configurations according to their value there. Repeating this gives r
pairs with triangular field dependence. Each additional test can then
be integrated directly at its first differing site.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Matrix Mbl.Memory Mbl.Intervals Mbl.Probability.Front MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Rotation

open Function Mbl.Probability

namespace Cluster

variable {I : Finset ℤ} {r : ℕ} {δ : ℝ} {ω : Sample}

abbrev Row (I : Finset ℤ) := Config I × Config I

/-- The k-th pair differs at a site left unchanged by all later pairs. -/
def Ordered (p : Fin r → Row I) : Prop :=
  ∀ k, ∃ i : ↥I, (p k).1 i ≠ (p k).2 i ∧ ∀ l, k < l → (p l).1 i = (p l).2 i

def close (p : Row I) (δ : ℝ) (ω : Sample) : Prop :=
  |energy I 1 ω p.1 - energy I 1 ω p.2| < δ

def crowded (I : Finset ℤ) (r : ℕ) (δ : ℝ) : Set Sample :=
  {ω | ∃ S : Finset (Config I), 2^r < S.card ∧ ∀ x ∈ S, ∀ y ∈ S, close (x,y) δ ω}

lemma halve {S : Finset (Config I)} (h : 2^(r+1) < S.card) (i : ↥I) :
    ∃ T ⊆ S, 2^r < T.card ∧ ∀ x ∈ T, ∀ y ∈ T, x i = y i := by
  let P := fun x : Config I => x i = true
  by_cases h₁ : 2^r < (S.filter P).card
  · exact ⟨_,filter_subset P S,h₁,fun _ hx _ hy =>
      (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm⟩
  have h₂ : 2^r < (S.filter (fun x => ¬ P x)).card := by
    rw [pow_succ] at h
    have := card_filter_add_card_filter_not (s := S) P
    omega
  refine ⟨_,filter_subset _ _,h₂,fun x hx y hy => ?_⟩
  have hx' : x i ≠ true := (mem_filter.mp hx).2
  have hy' : y i ≠ true := (mem_filter.mp hy).2
  cases h : x i <;> cases h' : y i <;> simp_all

lemma rows {S : Finset (Config I)} (h : 2^r < S.card) :
    ∃ p : Fin r → Row I, Ordered p ∧ ∀ k, (p k).1 ∈ S ∧ (p k).2 ∈ S := by
  induction r generalizing S with
  | zero => exact ⟨Fin.elim0,fun k => k.elim0,fun k => k.elim0⟩
  | succ r ih =>
    obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp
      (lt_of_le_of_lt (one_le_pow₀ (by norm_num)) h)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    obtain ⟨T,ht,hc,he⟩ := halve h i
    obtain ⟨p,hp,hp'⟩ := ih hc
    refine ⟨Fin.cons (α := fun _ => Row I) (x,y) p,?_,?_⟩
    · intro k
      cases k using Fin.cases with
      | zero =>
        refine ⟨i,by simpa,?_⟩
        intro l hl
        cases l using Fin.cases with
        | zero => exact (lt_irrefl _ hl).elim
        | succ l => simpa using he _ (hp' l).1 _ (hp' l).2
      | succ k =>
        obtain ⟨j,hj,hj'⟩ := hp k
        refine ⟨j,by simpa,?_⟩
        intro l hl
        cases l using Fin.cases with
        | zero => exact (Fin.not_lt_zero _ hl).elim
        | succ l => simpa using hj' l (Fin.succ_lt_succ_iff.mp hl)
    · intro k
      cases k using Fin.cases with
      | zero => simpa using And.intro hx hy
      | succ k => simpa using And.intro (ht (hp' k).1) (ht (hp' k).2)

lemma close_measurable (p : Row I) (δ : ℝ) :
    MeasurableSet[localSpace field I] {ω | close p δ ω} := by
  let _ : MeasurableSpace Sample := localSpace field I
  exact measurableSet_lt (continuous_abs.measurable.comp
    ((local_energy_measurable I 1 p.1).sub (local_energy_measurable I 1 p.2))) measurable_const

lemma crowded_measurable (I : Finset ℤ) (r : ℕ) (δ : ℝ) :
    MeasurableSet[localSpace field I] (crowded I r δ) := by
  let _ : MeasurableSpace Sample := localSpace field I
  simp only [crowded,Set.ofPred_exists,Set.ofPred_and,Set.ofPred_forall]
  refine MeasurableSet.iUnion fun S => MeasurableSet.inter ?_ ?_
  · exact MeasurableSet.const _
  · exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun y => MeasurableSet.iInter fun _ => close_measurable _ _

lemma close_invariant {p : Row I} {i : ↥I} (hi : p.1 i = p.2 i) {v : ℝ}
    (h : close p δ (update ω i.val v)) : close p δ ω := by
  have hs : Ising.spin i p.1 = Ising.spin i p.2 := by simp [Ising.spin,hi]
  have h₁ := energy_update p.1 1 ω i v (ω i.val)
  have h₂ := energy_update p.2 1 ω i v (ω i.val)
  rw [update_eq_self,hs] at h₁
  rw [update_eq_self] at h₂
  unfold close at *
  rwa [show energy I 1 ω p.1 - energy I 1 ω p.2 =
    energy I 1 (update ω i.val v) p.1 - energy I 1 (update ω i.val v) p.2 by linarith]

def joint (p : Fin r → Row I) (δ : ℝ) : Set Sample := {ω | ∀ k, close (p k) δ ω}

lemma joint_upper (hδ : 0 ≤ δ) {p : Fin r → Row I} (hp : Ordered p) :
    LocalUpper field disorder I (joint p δ) (δ^r) := by
  induction r with
  | zero =>
    intro V _
    rw [pow_zero,one_mul]
    exact measureReal_mono Set.inter_subset_right
  | succ r ih =>
    let q := fun j : Fin r => p j.succ
    have hq : Ordered q := by
      intro j
      obtain ⟨i,hi,h⟩ := hp j.succ
      exact ⟨i,hi,fun l hl => h l.succ (Fin.succ_lt_succ_iff.mpr hl)⟩
    obtain ⟨i,hi,he⟩ := hp 0
    intro V hV
    let S := {ω | close (p 0) δ ω}
    let D := joint q δ ∩ V
    have hS : MeasurableSet S := localSpace_le field_le _ _ (close_measurable _ _)
    have hD : MeasurableSet D := by
      apply MeasurableSet.inter _ (localSpace_le field_le _ _ hV)
      simp only [joint,Set.ofPred_forall]
      exact MeasurableSet.iInter fun j => localSpace_le field_le _ _ (close_measurable _ _)
    have h₁ : disorder (S ∩ D) ≤ powerLaw (1/2) 1 (2*δ/1) * disorder D :=
      (conditional_field i.val).section_inter hS hD
        (fun ω v hh => ⟨fun k => close_invariant (he k.succ (Fin.succ_pos k)) (hh.1 k),
          (exterior hV (i := i.val) i.property ω v).mp hh.2⟩)
        (fun ω _ _ hν => (gap_secant zero_lt_one hi S).section_bound hν zero_lt_one hδ
          (fun _ h => le_of_lt h) ω)
    have h₂ := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h₁
    rw [Real.rpow_one,show (1/2:ℝ)*(2*δ/1) = δ by ring,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal hδ] at h₂
    rw [pow_succ',mul_assoc]
    exact (measureReal_mono (show joint p δ ∩ V ⊆ S ∩ D from
      fun _ h => ⟨h.1 0,fun k => h.1 k.succ,h.2⟩)).trans
      (h₂.trans (mul_le_mul_of_nonneg_left (ih hq V hV) hδ))

/-- Only bounded individual densities are needed for the ordered tests.
The exponential dependence is on the number of sites times the number
of pivots, even though a cluster may contain exponentially many levels. -/
theorem crowded_upper (I : Finset ℤ) (r : ℕ) (hδ : 0 ≤ δ) :
    LocalUpper field disorder I (crowded I r δ) ((4^I.card * δ)^r) := by
  classical
  let T := univ.filter (Ordered (I := I) (r := r))
  have hh := LocalUpper.union (E := fun p => joint p δ) T (fun _ => δ^r)
    (fun _ h => joint_upper hδ (mem_filter.mp h).2)
  refine (hh.restrict ?_).mono ?_
  · rintro ω ⟨S,hS,h⟩
    obtain ⟨p,hp,hs⟩ := rows hS
    exact Set.mem_iUnion₂.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,hp⟩,
      fun k => h _ (hs k).1 _ (hs k).2⟩
  · rw [sum_const,nsmul_eq_mul,mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hδ _)
    have h₁ : Fintype.card (Config I) = 2^I.card := by
      change Fintype.card (↥I → Bool) = _
      rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]
    have h₂ := card_le_univ T
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,h₁,← mul_pow] at h₂
    norm_num at h₂
    exact_mod_cast h₂

end Cluster

end Rotation

end Mbl.Heisenberg
