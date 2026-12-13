module

public import Squeezing.HybridCasimir

@[expose] public section

/-! # Total spin of the fully polarized state -/

noncomputable section
namespace Squeezing.HybridCasimir
open ChainOperators Exchange

theorem y_plusX (N : ℕ) :
    transverse N 1 0 (plusX N) = (-Complex.I) • jz N (plusX N) := by
  rw [←PathQuench.transverse_z, transverse, transverse, sum_apply, sum_apply, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply PiLp.ext
  intro x
  change z x i * ((0:ℂ)*plusX N x+(-(1:ℂ)*Complex.I)*plusX N x) =
    -Complex.I * (z x i*((1:ℂ)*plusX N x+(-(0:ℂ)*Complex.I)*plusX N x))
  ring

theorem casimir_plusX (N : ℕ) :
    casimir N (plusX N) = (((N:ℝ)*(N+2)/4:ℝ):ℂ) • plusX N := by
  have happ (A B : Op N) (v : Space N) : (A*B) v = A (B v) := rfl
  have hy := DFunLike.congr_fun (spin_algebra N).2.1 (plusX N)
  simp only [sub_apply,happ,smul_apply,y_plusX,jx_plusX,map_smul] at hy
  rw [sub_eq_iff_eq_add] at hy
  simp only [casimir,add_apply,pow_two,happ,jx_plusX,y_plusX,map_smul,hy]
  apply PiLp.ext
  intro x
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  push_cast
  ring_nf
  norm_num [Complex.I_sq]

end Squeezing.HybridCasimir
