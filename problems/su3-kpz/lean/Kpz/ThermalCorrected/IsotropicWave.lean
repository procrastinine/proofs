import Kpz.ThermalCorrected.PhysicalPowers
import Kpz.YangianCorrected.Cartesian

/-!
# Rotational symmetry of the thermal wave

In a finite system, the Ward identity for simultaneous rotations
determines the entire tensor of two-spin functions at every time.
The physical space may be a sum of spins with multiplicities.
-/

noncomputable section

open Matrix MeasureTheory Filter Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Singlet Kpz.Rows Kpz.Yangian Kpz.ThermalState Kpz.ThermalTransport.Auxiliary
open scoped Topology InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.FiniteRow

variable {d n N r : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {η : Bond d} {B β t v C ρ : ℝ}

open Kpz.Yangian.Corrected

variable {S : Cartesian (One d)} {q p z : One d} {v : Fin 3 → ℝ}
    {i j : Fin n}

structure Isotropic (η : Bond d) (S : Cartesian (One d)) : Prop where
  herm : ∀ a, (S a)ᴴ = S a
  vector : Cartesian.Vector S S
  conserves : ∀ a, η.Conserves (S a)

def component (S : Cartesian (One d)) (v : Fin 3 → ℝ) : One d :=
  ∑ a, (v a:ℂ) • S a

def lengthSq (v : Fin 3 → ℝ) := ∑ a, v a ^ 2

def mixed (η : Bond d) (β t : ℝ) (i j : Fin n) (p q : One d) (D : Obs d n := η.HZ 0 n) :=
  gibbs D β (loc i p * evo (η.HZ 0 n) t (loc j q))

lemma total_evo (hc : η.Conserves p) (q : One d) (i : Fin n) (t : ℝ) :
    adM (∑ j, loc j p) (evo (η.HZ 0 n) t (loc i q)) =
      evo (η.HZ 0 n) t (loc i (adM p q)) := by
  rw [← total_ad,ad_apply,ad_apply,evo_sub,evo_mul,evo_mul,
    evo_of_commute (η.HZ_comm_total hc 0 n)]

variable {D : Obs d n}

lemma mixed_ward (hc : η.Conserves p) (hD : Commute D (∑ j, loc j p)) (q z : One d) (i j : Fin n) (β t : ℝ) :
    mixed (D:=D) η β t i j (adM p q) z + mixed (D:=D) η β t i j q (adM p z) = 0 := by
  have h : gibbs D β (adM (∑ j, loc j p) (loc i q * evo (η.HZ 0 n) t (loc j z))) = 0 := by
    rw [ad_apply,gibbs_sub,gibbs_cycle _ _ _ _ hD,sub_self]
  rw [ad_mul,total_ad,total_evo hc,gibbs_add] at h
  exact h

lemma mixed_equal (hc : η.Conserves p) (hD : Commute D (∑ j, loc j p)) (h : adM p q = Complex.I • z)
    (h' : adM p z = -(Complex.I • q)) (i j : Fin n) (β t : ℝ) :
    mixed (D:=D) η β t i j q q = mixed (D:=D) η β t i j z z := by
  have he := mixed_ward hc hD q z i j β t
  rw [h,h',mixed,mixed,loc_smul,loc_neg,loc_smul,evo_neg,evo_smul,
    smul_mul_assoc,mul_neg,mul_smul_comm,gibbs_smul,gibbs_neg,gibbs_smul,
    ← sub_eq_add_neg,sub_eq_zero] at he
  exact mul_left_cancel₀ Complex.I_ne_zero he.symm

lemma mixed_zero (hc : η.Conserves p) (hD : Commute D (∑ j, loc j p)) (h : adM p q = Complex.I • z)
    (i j : Fin n) (β t : ℝ) :
    mixed (D:=D) η β t i j p z = 0 ∧ mixed (D:=D) η β t i j z p = 0 := by
  have hz : adM p p = 0 := by rw [ad_apply,sub_self]
  have ha := mixed_ward hc hD p q i j β t
  have hb := mixed_ward hc hD q p i j β t
  rw [h,hz,mixed,mixed,loc_zero,loc_smul,evo_smul,mul_smul_comm,zero_mul,
    gibbs_smul,gibbs_zero_matrix,zero_add] at ha
  rw [h,hz,mixed,mixed,loc_zero,loc_smul,evo_zero_arg,smul_mul_assoc,mul_zero,
    gibbs_smul,gibbs_zero_matrix,add_zero] at hb
  exact ⟨(mul_eq_zero.mp ha).resolve_left Complex.I_ne_zero,
    (mul_eq_zero.mp hb).resolve_left Complex.I_ne_zero⟩

namespace Isotropic

variable (h : Isotropic η S)
include h

theorem mixed_table_of_commute (hD : ∀ a, Commute D (∑ j, loc j (S a))) (i j : Fin n) (β t : ℝ) (a b : Fin 3) :
    mixed (D:=D) η β t i j (S a) (S b) =
      if a=b then mixed (D:=D) η β t i j (S 2) (S 2) else 0 := by
  have h₁ := mixed_equal (h.conserves 0) (hD 0) h.vector.xy h.vector.xz i j β t
  have h₂ := mixed_equal (h.conserves 1) (hD 1) h.vector.yz h.vector.yx i j β t
  obtain ⟨h₃,h₄⟩ := mixed_zero (h.conserves 0) (hD 0) h.vector.xy i j β t
  obtain ⟨h₅,h₆⟩ := mixed_zero (h.conserves 1) (hD 1) h.vector.yz i j β t
  obtain ⟨h₇,h₈⟩ := mixed_zero (h.conserves 2) (hD 2) h.vector.zx i j β t
  fin_cases a <;> fin_cases b <;> simp [h₁,← h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem component_pair_of_commute (hD : ∀ a, Commute D (∑ j, loc j (S a))) (i j : Fin n) (β t : ℝ) (v : Fin 3 → ℝ) :
    mixed (D:=D) η β t i j (component S v) (component S v) =
      (lengthSq v:ℂ) * mixed (D:=D) η β t i j (S 2) (S 2) := by
  have he : evo (η.HZ 0 n) t (loc j (component S v)) =
      ∑ a, (v a:ℂ) • evo (η.HZ 0 n) t (loc j (S a)) := by
    simp only [component,evo,loc_sum,loc_smul,Finset.mul_sum,Finset.sum_mul,
      mul_smul_comm,smul_mul_assoc]
  calc
    _ = ∑ a, ∑ b, (v a:ℂ) * ((v b:ℂ) * mixed (D:=D) η β t i j (S a) (S b)) := by
      rw [mixed,he,component,loc_sum,Finset.sum_mul,gibbs_sum]
      refine sum_congr rfl fun a _ => ?_
      simp only [Finset.mul_sum,gibbs_sum,loc_smul,smul_mul_assoc,mul_smul_comm,gibbs_smul,mixed]
      exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
    _ = _ := by
      rw [lengthSq,Complex.ofReal_sum,Finset.sum_mul]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_eq_single a]
      · rw [h.mixed_table_of_commute hD,ite_eq_left rfl,Complex.ofReal_pow,sq,mul_assoc]
      · intro b _ hb
        rw [h.mixed_table_of_commute hD,ite_eq_right hb.symm,mul_zero,mul_zero]
      · exact fun hf => False.elim (hf (mem_univ _))

theorem mixed_table (i j : Fin n) (β t : ℝ) (a b : Fin 3) :
    mixed η β t i j (S a) (S b) =
      if a=b then mixed η β t i j (S 2) (S 2) else 0 :=
  h.mixed_table_of_commute (fun c => η.HZ_comm_total (h.conserves c) 0 n) i j β t a b

theorem component_pair (i j : Fin n) (β t : ℝ) (v : Fin 3 → ℝ) :
    mixed η β t i j (component S v) (component S v) =
      (lengthSq v:ℂ) * mixed η β t i j (S 2) (S 2) :=
  h.component_pair_of_commute (fun a => η.HZ_comm_total (h.conserves a) 0 n) i j β t v

theorem basis_zero (a : Fin 3) (β : ℝ) : ZeroSpin η β (S a) := by
  fin_cases a
  · exact zeroSpin_commutator (h.conserves 1) h.vector.yz β
  · exact zeroSpin_commutator (h.conserves 2) h.vector.zx β
  · exact zeroSpin_commutator (h.conserves 0) h.vector.xy β

theorem basis_trace (a : Fin 3) : trace (S a) = 0 := by
  fin_cases a
  · exact trace_commutator h.vector.yz
  · exact trace_commutator h.vector.zx
  · exact trace_commutator h.vector.xy

theorem component_zero (v : Fin 3 → ℝ) (β : ℝ) : ZeroSpin η β (component S v) := by
  intro m i
  rw [component,loc_sum,gibbs_sum]
  exact sum_eq_zero fun a _ => by rw [loc_smul,gibbs_smul,h.basis_zero a β _ _,mul_zero]

theorem component_trace (v : Fin 3 → ℝ) : trace (component S v) = 0 := by
  simp only [component,trace_sum,trace_smul,h.basis_trace,smul_zero,sum_const_zero]

theorem component_herm (v : Fin 3 → ℝ) : (component S v)ᴴ = component S v := by
  simp only [component,conjTranspose_sum,conjTranspose_smul,Complex.star_def,
    Complex.conj_ofReal,h.herm]

theorem component_conserved (v : Fin 3 → ℝ) : η.Conserves (component S v) := by
  rw [Bond.Conserves,component,loc_sum,loc_sum,← Finset.sum_add_distrib,
    Finset.sum_mul,Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [loc_smul,loc_smul,← smul_add,mul_smul_comm,smul_mul_assoc,h.conserves]

theorem basis_nonzero (hv : component S v ≠ 0) : S 2 ≠ 0 := by
  intro hz
  have h₁ : S 0 = 0 := by
    have he : adM (S 1) (S 2) = Complex.I • S 0 := h.vector.yz
    rw [hz,map_zero] at he
    exact (smul_eq_zero.mp he.symm).resolve_left Complex.I_ne_zero
  have h₂ : S 1 = 0 := by
    have he : adM (S 2) (S 0) = Complex.I • S 1 := h.vector.zx
    rw [h₁,map_zero] at he
    exact (smul_eq_zero.mp he.symm).resolve_left Complex.I_ne_zero
  exact hv (by simp [component,Fin.sum_univ_three,h₁,h₂,hz])

omit h [NeZero d] in
theorem length_pos (hv : component S v ≠ 0) : 0 < lengthSq v := by
  have hn : v ≠ 0 := fun he => hv (by simp [component,he])
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero hi⟩

end Isotropic
end Kpz.ThermalTransport.FiniteRow
