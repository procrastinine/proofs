module

public import Squeezing.GraphDynamicsComparison
public import Squeezing.FieldGroundAligned

@[expose] public section

/-!
# The transverse spin on the twisting reference state
-/

noncomputable section
namespace Squeezing.GraphSpin.Angle
variable {S q a b : ℝ} {d i j k l N : ℕ}

open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture
  GraphEnergy GraphDynamics GraphCost SpinTraces OAT Mixed Velocity
open Complex (I)
open scoped InnerProductSpace
open GibbsSymmetry
variable {Z : Op N}

def initial (N : ℕ) (a t : ℝ) := propagator (ideal N a) t (plusX N)

theorem initial_norm (N : ℕ) (a t : ℝ) : ‖initial N a t‖ = 1 := by
  rw [initial,time_norm (ideal_symmetric _ _),plusX_norm]

theorem initial_charge (N : ℕ) (a t : ℝ) : ‖jz N (initial N a t)‖^2 = N/4 := by
  rw [initial,←mul_apply_eq_comp,(propagator_commutes (ideal_charge N a) t).symm.eq,
    mul_apply_eq_comp,time_norm (ideal_symmetric _ _)]
  exact (FieldGround.saturated_moments (plusX_norm N) (FieldGround.aligned_mean N)).2.2.2

theorem initial_zero (N : ℕ) : ‖jy N (plusX N)‖ ≤ Real.sqrt N := by
  obtain ⟨h,_,_,hz⟩ := FieldGround.saturated_moments (plusX_norm N) (FieldGround.aligned_mean N)
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [h,norm_smul,norm_neg,Complex.norm_I,one_mul,hz,Real.sq_sqrt (by positivity)]
  linarith [Nat.cast_nonneg (α:=ℝ) N]

theorem ideal_commutator (N : ℕ) :
    jy N*(jz N)^2-(jz N)^2*jy N =
      (2*I) • (jx N*jz N) - jy N := by
  have hy : jy N*jz N - jz N*jy N = I • jx N := (spin_algebra N).2.1
  have hx : jz N*jx N - jx N*jz N = I • jy N := (spin_algebra N).2.2
  have he : jy N*(jz N)^2-(jz N)^2*jy N =
      (jy N*jz N-jz N*jy N)*jz N + jz N*(jy N*jz N-jz N*jy N) := by
    simp only [sq,mul_sub,sub_mul,mul_assoc]
    abel
  rw [he,hy,scalar_mul,mul_scalar,sub_eq_iff_eq_add'.mp hx,smul_add,smul_smul,Complex.I_mul_I]
  module

theorem ideal_rate (hn : 0 < N) (a t : ℝ) :
    ‖(ideal N a*jy N-jy N*ideal N a) (initial N a t)‖ ≤ |a| * Real.sqrt N := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hn' : (0:ℝ) < N := by positivity
  have hs : (1:ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.mpr hN
  have hq : ‖jz N (initial N a t)‖ ≤ Real.sqrt N := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [initial_charge,Real.sq_sqrt hn'.le]
    linarith
  have hh : ‖(jy N*(jz N)^2-(jz N)^2*jy N) (initial N a t)‖ ≤ 2*N*Real.sqrt N := by
    rw [ideal_commutator,sub_apply,smul_apply,mul_apply_eq_comp]
    apply (norm_sub_le _ _).trans
    rw [norm_smul,norm_mul,Complex.norm_ofNat,Complex.norm_I,mul_one]
    have hx := ((jx N).le_opNorm (jz N (initial N a t))).trans
      (mul_le_mul (jx_norm N) hq (norm_nonneg _) (by positivity))
    have hy := ((jy N).le_opNorm (initial N a t)).trans
      (mul_le_mul_of_nonneg_right (transverse_norm N 1 0 (by norm_num)) (norm_nonneg _))
    rw [initial_norm] at hy
    linarith only [hx,hy,mul_le_mul_of_nonneg_left hs hn'.le]
  rw [GraphCost.ideal,scalar_mul,mul_scalar,←scalar_sub,smul_apply,norm_smul,Complex.norm_real,
    Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : 0 < 2*(N:ℝ)),sub_apply,norm_sub_rev,
    ←sub_apply]
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ |a| / (2*(N:ℝ)))).trans_eq
    (by field_simp)

theorem initial_transverse (hn : 0 < N) (a t : ℝ) :
    ‖jy N (initial N a t)‖ ≤ (1+|t| * |a|)*Real.sqrt N := by
  have ht := duhamel (x:=plusX N) (ideal_symmetric N a) (ideal N a) (jy N) t
    (fun b => ideal_rate hn a b)
  refine (norm_le_norm_sub_add _ (propagator (ideal N a) t (jy N (plusX N)))).trans ?_
  rw [time_norm (ideal_symmetric _ _)]
  exact (add_le_add ht (initial_zero N)).trans_eq (by ring)

end Squeezing.GraphSpin.Angle
