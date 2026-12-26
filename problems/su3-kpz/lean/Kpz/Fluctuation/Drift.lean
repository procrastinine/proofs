import Kpz.Fluctuation.Innovation

/-!
# The error of a prediction kept fixed across several sites

The deterministic part of a register entry relaxes to its trace.
Consequently the mean square error of a fixed prediction increases
by at most a constant times the loss per site, even if the same
prediction is used for a long interval.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]

open Kpz.Profile.Scatter

def mass (F : Colours α d) := ∑ i, ∑ j, ms (F i j)
def constants (α : Type) [DecidableEq α] (c : Fin d → Fin d → ℂ) : Colours α d :=
  fun i j => c i j • 1
def means (G : Gate α d) (i j : Fin d) := ntr (entries G i j)

omit [NeZero d] [Nonempty α] in
lemma mass_from_error (P F : Colours α d) :
    mass F ≤ 2*(mass P + separation P F) := by
  have h (i j : Fin d) := ms_sub_le (P i j) (P i j-F i j)
  simp only [sub_sub_cancel] at h
  simpa only [mass,separation,← Finset.mul_sum,sum_add_distrib] using
    (sum_le_sum fun i _ => sum_le_sum fun j _ => h i j)

omit [Nonempty α] in
lemma input_trace (G : Gate α d) (X : Mat α) :
    ntr (G.Rᴴ * auxHom α (Fin d) X * G.R) = ntr X := by
  rw [ntr_mul_comm,← mul_assoc,G.unit_right,one_mul,← trace_right,ptrS_auxHom]

variable {G : Gate α d} {X : Colours α d} {z : ℂ} {c : Fin d → Fin d → ℂ}

omit [Nonempty α] in
lemma register_trace (h : Carries G X z) (hz : z ≠ 0) (i j : Fin d) :
    ntr (X i j) = 0 := by
  have h₁ := congrArg ntr (h.charges i j).contract
  rw [trace_right,input_trace,ntr_smul,sub_mul,one_mul] at h₁
  have hz' : ((‖z‖^2:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))
  exact (mul_eq_zero.mp ((sub_eq_self.mp h₁.symm))).resolve_left hz'

lemma affine_means (h : Carries G X z) : AffineEntry G X (means G) z := by
  intro i j
  obtain ⟨b,hb⟩ := h.entries i j
  change entries G i j = b • 1 + z • X j i at hb
  rw [means,hb,ntr_add,ntr_smul,ntr_smul,ntr_one,mul_one]
  by_cases hz : z = 0
  · simp [hz]
  rw [register_trace h hz,mul_zero,add_zero]

omit [NeZero d] in
lemma ms_mean (A : Mat α) : ms (ntr A • (1 : Mat α)) ≤ ms A := by
  have h := ms_nonneg (ntr A • (1 : Mat α)-A)
  rw [ms_sub,conjTranspose_smul,conjTranspose_one,Matrix.smul_mul,one_mul,ntr_smul] at h
  have he : ms (ntr A • (1 : Mat α)) = (star (ntr A)*ntr A).re := by
    rw [ms,conjTranspose_smul,conjTranspose_one,Matrix.smul_mul,one_mul,ntr_smul,ntr_smul,
      ntr_one,mul_one]
  linarith

omit [NeZero d] in
lemma mass_means (G : Gate α d) : mass (constants α (means G)) ≤ d :=
  (sum_le_sum fun i _ => sum_le_sum fun j _ => ms_mean (entries G i j)).trans_eq
    (entries_energy G)

omit [Nonempty α] in
lemma advance_mean (P : Colours α d) (c : Fin d → Fin d → ℂ) (z : ℂ)
    (O : Colours (α × Fin d) d) (i j : Fin d) :
    ptrS (advance P c z O i j) =
      ((1-‖z‖^2:ℝ):ℂ) • P i j + ((‖z‖^2:ℝ):ℂ) • (c i j • 1) := by
  rw [advance,ptrS_add,ptrS_auxHom,ptrS_smul,increment,residual_zero,smul_zero,add_zero]

omit [Nonempty α] in
lemma advance_fixed (P F : Colours α d) (c : Fin d → Fin d → ℂ) (z : ℂ)
    (O : Colours (α × Fin d) d) (hm : mass (advance P c z O) = mass P) :
    separation (advance P c z O) (placed (auxHom α (Fin d)) F) ≤
      separation P F + ‖z‖^2 * (mass P + mass (constants α c) + 2*mass F) := by
  have h (i j : Fin d) :
      ms (advance P c z O i j-auxHom α (Fin d) (F i j)) ≤
        ms (advance P c z O i j) - ms (P i j) + ms (P i j-F i j) +
        ‖z‖^2 * (ms (P i j) + ms (c i j • (1 : Mat α)) + 2*ms (F i j)) := by
    rw [ms_sub,ms_sub,ms_aux,← trace_right,ptrS_mul_aux,← ptrS_star,advance_mean,
      conjTranspose_add,conjTranspose_smul,conjTranspose_smul ((‖z‖^2:ℝ):ℂ),
      Complex.star_def,Complex.conj_ofReal,Complex.conj_ofReal,Matrix.add_mul,
      Matrix.smul_mul,Matrix.smul_mul,ntr_add,ntr_smul,ntr_smul,Complex.add_re,
      Complex.re_ofReal_mul,Complex.re_ofReal_mul]
    have h₁ := ms_nonneg (P i j-F i j)
    have h₂ := ms_nonneg (c i j • (1 : Mat α)+F i j)
    rw [ms_sub] at h₁
    rw [ms_add] at h₂
    linarith only [mul_nonneg (sq_nonneg ‖z‖) (add_nonneg h₁ h₂)]
  have hh := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => h i j
  simp only [sum_add_distrib,sum_sub_distrib,← Finset.mul_sum] at hh
  unfold mass at hm
  rw [hm,sub_self,zero_add] at hh
  exact hh

end Kpz.Fluctuation
