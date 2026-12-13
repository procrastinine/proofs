module

public import Squeezing.GraphEnergyBound

@[expose] public section

/-!
# The uniform mode

Subtracting the uniform mode of the graph subtracts the full collective
Casimir divided by the number of spins. Centering decouples this mode
from all the others, so it can be restored at eigenvalue one before
applying the quadratic bound.
-/

noncomputable section
namespace Squeezing.GraphEnergy
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert
open scoped InnerProductSpace

open CollectiveTraces QuarticThermal

variable {N : ℕ} {T : Mat N} {b : ℝ}

def uniform (N : ℕ) : Mat N := Matrix.of fun _ _ => (N:ℝ)⁻¹

theorem uniform_apply (i j : Fin N) : uniform N i j = (N:ℝ)⁻¹ := rfl

theorem uniform_symm (N : ℕ) : (uniform N).IsSymm := by
  exact Matrix.ext fun _ _ => rfl

theorem uniform_square (hn : 0 < N) : uniform N * uniform N = uniform N := by
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply,uniform_apply,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem Upper.zero_right (h : Upper T b) : T * uniform N = 0 := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply,uniform_apply,←Finset.sum_mul,h.center,zero_mul,Matrix.zero_apply]

theorem Upper.zero_left (h : Upper T b) : uniform N * T = 0 := by
  have hh := congrArg Matrix.transpose h.zero_right
  rwa [Matrix.transpose_mul,(uniform_symm N).eq,h.symm.eq,Matrix.transpose_zero] at hh

theorem Upper.restore (h : Upper T 1) (hn : 0 < N) :
    (1-(uniform N+T)).PosSemidef := by
  let P := 1-uniform N
  have hP : P*P = P := by
    unfold P
    rw [sub_mul,one_mul,mul_sub,mul_one,uniform_square hn]
    abel
  have hl : P*T = T := by rw [show P = 1-uniform N from rfl,sub_mul,one_mul,h.zero_left,sub_zero]
  have hr : T*P = T := by rw [show P = 1-uniform N from rfl,mul_sub,mul_one,h.zero_right,sub_zero]
  have hs : P.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr
    (Matrix.isSymm_one.sub (uniform_symm N))
  have hh := h.bound.mul_mul_conjTranspose_same P
  rw [one_smul,hs.eq,mul_sub P 1 T,mul_one,hl,sub_mul P T P,hP,hr] at hh
  rwa [←sub_sub]

theorem uniform_trace (hn : 0 < N) : (uniform N).trace = 1 := by
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  simp only [Matrix.trace,Matrix.diag_apply,uniform_apply,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_inv_cancel₀ hn'.ne']

theorem Upper.restore_frob (h : Upper T b) (hn : 0 < N) :
    frob (uniform N + T) = 1 + frob T := by
  rw [←trace_square ((uniform_symm N).add h.symm),sq,add_mul,mul_add,mul_add,uniform_square hn,
    h.zero_left,h.zero_right,zero_add,add_zero,←sq,Matrix.trace_add,uniform_trace hn,
    trace_square h.symm]

theorem restore_diag (hn : 0 < N) (T : Mat N) : diag (uniform N + T) ≤ 1 + diag T := by
  rw [←uniform_trace hn,diag,diag,Matrix.trace,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [Matrix.diag_apply,Matrix.add_apply,uniform_apply]
  exact (abs_add_le _ _).trans_eq (by rw [abs_of_nonneg (show 0 ≤ (N:ℝ)⁻¹ by positivity)])

theorem component_uniform (A : Single) (N : ℕ) :
    component A (uniform N) = (((N:ℝ)⁻¹:ℝ):ℂ) • (halfSpin N A)^2 := by
  have hs : halfSpin N A = ∑ i : Fin N, site A i := by
    rw [halfSpin,sumLocal,Finset.smul_sum]
    rfl
  rw [hs,sq,Finset.sum_mul]
  simp only [component,uniform_apply,Finset.smul_sum,Finset.mul_sum]

theorem V_uniform (N : ℕ) :
    V (uniform N) (uniform N) (uniform N) = (((N:ℝ)⁻¹:ℝ):ℂ) • casimir N := by
  rw [V,component_uniform,component_uniform,component_uniform,casimir,x_halfSpin,
    y_halfSpin,z_halfSpin]
  module

theorem deficit_form (hn : 0 < N) (v : Space N) :
    expval (deficit N) v =
      (N/4+1/2)*‖v‖^2-expval (V (uniform N) (uniform N) (uniform N)) v := by
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  rw [deficit,eval_sub,V_uniform,expval_rsmul,eval_one,
    show (N:ℝ)/2*((N:ℝ)/2+1)/N = (N:ℝ)/4+1/2 by field_simp; ring]

theorem Upper.scale_to_one (h : Upper T b) (hb : 0 < b) : Upper (b⁻¹ • T) 1 := by
  refine ⟨h.symm.smul _,?_,?_⟩
  · intro i
    simp only [Matrix.smul_apply,smul_eq_mul,←Finset.mul_sum,h.center,mul_zero]
  have hh := h.bound.smul (inv_pos.mpr hb).le
  rwa [smul_sub,smul_smul,inv_mul_cancel₀ hb.ne'] at hh

end Squeezing.GraphEnergy
