module

public import Squeezing.SpinWaveMultipliers

@[expose] public section

/-!
# The normal modes and the tilt orthogonal to the uniform charge
-/

noncomputable section
namespace Squeezing.SpinWave
open Filter Real RotationSpectrum
open scoped Topology
open WaveLocalization WaveLocalization.Pair
open scoped InnerProductSpace
variable {ι ι' : Type} [Fintype ι] [Fintype ι']
variable {C L : Operator ι} {K γ m q t : ℝ}


/-- A basis diagonalizing the wave energy. From the mode coordinates to
sites, S contains the positive square root of C and T its inverse. -/
structure Modes (ι' : Type) [Fintype ι'] (C L : Operator ι) (K : ℝ) where
  S : Vectors ι' ≃L[ℝ] Vectors ι
  T : Vectors ι' ≃L[ℝ] Vectors ι
  ω : ι' → ℝ
  large : 1 ≤ K
  upperS : ∀ x, ‖S x‖ ≤ K * ‖x‖
  upperT : ∀ x, ‖T x‖ ≤ K * ‖x‖
  dual : ∀ x y, ⟪T x,S y⟫_ℝ = ⟪x,y⟫_ℝ
  axial : ∀ x, C (T x) = S x
  planar : ∀ x, L (S x) = T (mulBy (fun i => ω i^2) x)
  selfC : ∀ u v, ⟪C u,v⟫_ℝ = ⟪u,C v⟫_ℝ
  selfL : ∀ u v, ⟪L u,v⟫_ℝ = ⟪u,L v⟫_ℝ

namespace Modes

variable (D : Modes ι' C L K)

include D in
theorem positive : 0 < K := zero_lt_one.trans_le D.large

theorem lowerS (v : Vectors ι') : ‖v‖ ≤ K*‖D.S v‖ := by
  by_cases h : v = 0
  · simp [h]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr h)
  rw [←sq,←real_inner_self_eq_norm_sq,←D.dual,mul_left_comm,←mul_assoc]
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    (D.upperT v) (norm_nonneg _))

theorem lowerT (v : Vectors ι') : ‖v‖ ≤ K*‖D.T v‖ := by
  by_cases h : v = 0
  · simp [h]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr h)
  rw [←sq,←real_inner_self_eq_norm_sq,←D.dual,real_inner_comm,mul_left_comm,←mul_assoc]
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    (D.upperS v) (norm_nonneg _))

variable {e : Vectors ι}

def a (e : Vectors ι) := D.T.symm e
def b (e : Vectors ι) := D.S.symm e
def speed (e : Vectors ι) := (‖D.b e‖^2)⁻¹
def tilt (e : Vectors ι) := D.a e - D.speed e • D.b e

@[simp] theorem T_a (e : Vectors ι) : D.T (D.a e) = e := D.T.apply_symm_apply _
@[simp] theorem S_b (e : Vectors ι) : D.S (D.b e) = e := D.S.apply_symm_apply _

theorem a_bound (he : ‖e‖ = 1) : ‖D.a e‖ ≤ K := by
  simpa only [T_a,he,mul_one] using D.lowerT (D.a e)

theorem b_bound (he : ‖e‖ = 1) : ‖D.b e‖ ≤ K := by
  simpa only [S_b,he,mul_one] using D.lowerS (D.b e)

theorem b_lower (he : ‖e‖ = 1) : 1 ≤ K * ‖D.b e‖ := by
  simpa only [S_b,he] using D.upperS (D.b e)

theorem b_pos (he : ‖e‖ = 1) : 0 < ‖D.b e‖ :=
  pos_of_mul_pos_right (zero_lt_one.trans_le (D.b_lower he)) D.positive.le

theorem speed_bounds (he : ‖e‖ = 1) :
    1 ≤ D.speed e * K^2 ∧ |D.speed e| ≤ K^2 := by
  have h := D.b_pos he
  have hb := pow_le_pow_left₀ zero_le_one (D.b_lower he) 2
  rw [one_pow,mul_pow] at hb
  rw [speed,abs_of_pos (by positivity)]
  constructor
  · rw [←div_eq_inv_mul,one_le_div (by positivity)]
    exact pow_le_pow_left₀ h.le (D.b_bound he) 2
  · rw [inv_le_iff_one_le_mul₀ (by positivity)]
    simpa [mul_comm] using hb

theorem ab (he : ‖e‖ = 1) : ⟪D.a e,D.b e⟫_ℝ = 1 := by
  rw [←D.dual,T_a,S_b,real_inner_self_eq_norm_sq,he,one_pow]

theorem orthogonal (he : ‖e‖ = 1) : ⟪D.tilt e,D.b e⟫_ℝ = 0 := by
  rw [tilt,inner_sub_left,D.ab he,real_inner_smul_left,real_inner_self_eq_norm_sq,
    speed,inv_mul_cancel₀ (pow_ne_zero 2 (D.b_pos he).ne'),sub_self]

theorem decompose (e : Vectors ι) :
    D.a e = D.tilt e + D.speed e • D.b e := (sub_add_cancel _ _).symm

theorem tilt_bound (he : ‖e‖ = 1) : ‖D.tilt e‖ ≤ K := by
  apply le_trans _ (D.a_bound he)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [D.decompose e,norm_add_sq_real,real_inner_smul_right,D.orthogonal he,
     mul_zero,mul_zero,add_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem charge_zero (hl : L e = 0) (i : ι') : D.ω i = 0 ∨ D.b e i = 0 := by
  have h := D.planar (D.b e)
  rw [S_b,hl,eq_comm,ContinuousLinearEquiv.map_eq_zero_iff] at h
  have hh : D.ω i ^2 * D.b e i = 0 := congrArg (fun v : Vectors ι' => v i) h
  exact (mul_eq_zero.mp hh).imp_left (fun h => sq_eq_zero_iff.mp h)

theorem constant (hl : L e = 0) (f : ℝ → ℝ) (hf : f 0 = 1) :
    mulBy (fun i => f (D.ω i)) (D.b e) = D.b e := by
  apply PiLp.ext
  intro i
  rcases D.charge_zero hl i with h|h <;> simp [h,hf]

end Modes
end Squeezing.SpinWave
