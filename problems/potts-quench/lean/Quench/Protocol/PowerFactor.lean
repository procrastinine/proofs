module

public import Quench.Protocol.Interpolation
public import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Normalized spectral powers

A factor consists of a subprobability vector in an orthonormal
basis and a phase of modulus at most one on each coordinate. At
a zero weight the entire function is identically zero. On the
right half-plane the resulting map is contractive, and on the
line of real part one its trace against any contraction has
modulus at most one.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def Contractive (A : H →ₗ[ℂ] H) := ∀ x, ‖A x‖ ≤ ‖x‖

theorem contractive_one : Contractive (1 : H →ₗ[ℂ] H) := fun _ => le_rfl

theorem Contractive.mul {A B : H →ₗ[ℂ] H} (hA : Contractive A) (hB : Contractive B) :
    Contractive (A * B) := fun x => (hA _).trans (hB x)

theorem Contractive.inner {A : H →ₗ[ℂ] H} (h : Contractive A) {x : H} (hx : ‖x‖ = 1) :
    ‖⟪x,A x⟫_ℂ‖ ≤ 1 :=
  (norm_inner_le_norm _ _).trans (by rw [hx,one_mul]; exact (h x).trans_eq hx)

theorem Contractive.trace [FiniteDimensional ℂ H] {A : H →ₗ[ℂ] H} (h : Contractive A) :
    ‖LinearMap.trace ℂ H A‖ ≤ Module.finrank ℂ H := by
  let e := stdOrthonormalBasis ℂ H
  rw [LinearMap.trace_eq_sum_inner A e]
  apply (norm_sum_le _ _).trans
  exact (Finset.sum_le_sum (fun j _ => h.inner (e.norm_eq_one j))).trans_eq (by simp)

abbrev EigenIndex (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  Fin (Module.finrank ℂ H)

structure PowerFactor (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  basis : OrthonormalBasis (EigenIndex H) ℂ H
  weight : EigenIndex H → ℝ
  unit : EigenIndex H → ℂ
  nonnegative : ∀ j, 0 ≤ weight j
  mass : ∑ j, weight j ≤ 1
  bound : ∀ j, ‖unit j‖ ≤ 1

namespace PowerFactor

variable (A : PowerFactor H) {s : ℂ}

def coeff (s : ℂ) (j : EigenIndex H) : ℂ :=
  if A.weight j = 0 then 0 else
    A.unit j * exp ((Real.log (A.weight j) : ℂ) * s)

def op (s : ℂ) := spectralMap A.basis (A.coeff s)

theorem weight_le_one (j : EigenIndex H) : A.weight j ≤ 1 :=
  (Finset.single_le_sum (f := A.weight) (fun j _ => A.nonnegative j)
    (Finset.mem_univ j)).trans A.mass

theorem coeff_norm {j : EigenIndex H} (h : A.weight j ≠ 0) (s : ℂ) :
    ‖A.coeff s j‖ = ‖A.unit j‖ * Real.exp (Real.log (A.weight j) * s.re) := by
  simp [coeff,h,norm_exp,mul_re]

theorem coeff_bound (hs : 0 ≤ s.re) (j : EigenIndex H) : ‖A.coeff s j‖ ≤ 1 := by
  by_cases h : A.weight j = 0
  · simp [coeff,h]
  rw [A.coeff_norm h]
  exact (mul_le_of_le_one_left (Real.exp_pos _).le (A.bound j)).trans (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (A.nonnegative _) (A.weight_le_one _)) hs))

theorem coeff_one (hs : s.re = 1) (j : EigenIndex H) : ‖A.coeff s j‖ ≤ A.weight j := by
  rcases (A.nonnegative j).eq_or_lt with h|h
  · simp [coeff,h.symm]
  rw [A.coeff_norm h.ne',hs,mul_one,Real.exp_log h]
  exact mul_le_of_le_one_left h.le (A.bound _)

theorem contraction (hs : 0 ≤ s.re) : Contractive (A.op s) := by
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← A.basis.sum_sq_norm_inner_right,← A.basis.sum_sq_norm_inner_right x]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [op,spectralMap_coordinate,norm_mul]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_left (norm_nonneg _) (A.coeff_bound hs j)) _

theorem trace (hs : s.re = 1) {B : H →ₗ[ℂ] H} (hb : Contractive B) :
    ‖LinearMap.trace ℂ H (B * A.op s)‖ ≤ 1 := by
  rw [LinearMap.trace_eq_sum_inner _ A.basis]
  apply (norm_sum_le _ _).trans
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) A.mass
  rw [mul_apply_eq_comp,op,spectralMap_basis,map_smul,inner_smul_right,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hb.inner (A.basis.norm_eq_one _))).trans
    (A.coeff_one hs j)

theorem differentiable {t : ℂ → ℂ} {v : ℂ → H} (ht : Differentiable ℂ t)
    (hv : Differentiable ℂ v) : Differentiable ℂ (fun s => A.op (t s) (v s)) := by
  simp only [op,spectralMap_apply]
  apply Differentiable.fun_sum
  intro j _
  have hc : Differentiable ℂ (fun s => A.coeff (t s) j) := by
    unfold coeff
    split_ifs <;> fun_prop
  have hi : Differentiable ℂ (fun s => ⟪A.basis j,v s⟫_ℂ) :=
    (innerSL ℂ (A.basis j)).differentiable.comp hv
  exact (hc.mul hi).smul (differentiable_const _)

end PowerFactor

end Quench.Protocol
end
