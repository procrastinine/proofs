import Kpz.ModeExclusion.PulseIntegral

/-!
# Bilinearity and separation by bounded tests
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Rows Kpz.Setting Kpz.Lax Kpz.ThermalState
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.Braid Kpz.Profile.Cut
open scoped Matrix.Norms.L2Operator InnerProductSpace
namespace Kpz.ModeExclusion.Quantum
variable {d L m : ℕ} [NeZero d] {x y z : Hs d} {K : ℝ}

open Factors

private lemma window_product (n : ℕ) (x y : Hs d) :
    (window n x y).product = emb (-(n:ℤ)) (2*n+1)
      (toMat (-(n:ℤ)) (2*n+1) x * toMat (-(n:ℤ)) (2*n+1) y) := rfl

def pair (d : ℕ) [NeZero d] : Hs d →L[ℂ] Hs d →L[ℂ] TraceSpace d :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℂ integral
    (by
      intro x x' y
      apply tendsto_nhds_unique (integral_window (x+x') y)
      refine ((integral_window x y).add (integral_window x' y)).congr ?_
      intro n
      simp only [window_product,toMat_add,Matrix.add_mul,emb_add,map_add])
    (by
      intro c x y
      apply tendsto_nhds_unique (integral_window (c • x) y)
      refine ((integral_window x y).const_smul c).congr ?_
      intro n
      simp only [window_product,toMat_smul,Matrix.smul_mul,emb_smul,map_smul])
    (by
      intro x y y'
      apply tendsto_nhds_unique (integral_window x (y+y'))
      refine ((integral_window x y).add (integral_window x y')).congr ?_
      intro n
      simp only [window_product,toMat_add,Matrix.mul_add,emb_add,map_add])
    (by
      intro c x y
      apply tendsto_nhds_unique (integral_window x (c • y))
      refine ((integral_window x y).const_smul c).congr ?_
      intro n
      simp only [window_product,toMat_smul,Matrix.mul_smul,emb_smul,map_smul]))
    1 (fun x y => by rw [one_mul];exact integral_norm x y)

lemma pair_norm (x y : Hs d) : ‖pair d x y‖ ≤ ‖x‖ * ‖y‖ := integral_norm x y

lemma pair_emb (a : ℤ) (X Y : Obs d L) :
    pair d (emb a L X) (emb a L Y) = observe d (emb a L (X*Y)) := integral_emb a X Y

theorem test_apply {K : ℝ} (hz : Limited K z) (x : Hs d) :
    ‖⟪z,x⟫_ℂ‖ ≤ K * ‖observe d x‖ := by
  refine (closure_minimal (t := {w : Hs d | ‖⟪w,x⟫_ℂ‖ ≤ K * ‖observe d x‖}) ?_
    (isClosed_le (continuous_id.inner continuous_const).norm continuous_const)) hz
  rintro _ ⟨a,L,Z,hZ,rfl⟩
  change ‖⟪emb a L Z,x⟫_ℂ‖ ≤ _
  have hk := (norm_nonneg _).trans hZ
  rcases hk.eq_or_lt with he|hp
  · subst K
    have h := norm_le_zero_iff.mp hZ
    rw [h,show emb a L (0 : Obs d L) = 0 from map_zero (embL a L),inner_zero_left,
      norm_zero,zero_mul]
  let V := ((K:ℂ)⁻¹) • Z
  have hv : ‖V‖ ≤ 1 := by
    rw [show V = _ from rfl,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hp.le,
      inv_mul_le_iff₀ hp,mul_one]
    exact hZ
  let f : Test d := ⟨emb a L V,Limited.localMatrix hv⟩
  have h : emb a L Z = (K:ℂ) • f.val := by
    change emb a L Z = (K:ℂ) • emb a L ((K:ℂ)⁻¹ • Z)
    rw [emb_smul,smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hp.ne')]
  rw [h,inner_smul_left,norm_mul,RCLike.norm_conj,Complex.norm_real,Real.norm_of_nonneg hp.le]
  exact mul_le_mul_of_nonneg_left ((observe d x).norm_coe_le_norm f) hp.le

theorem observe_injective (d : ℕ) [NeZero d] : Function.Injective (observe d) := by
  intro x y h
  refine sub_eq_zero.mp ?_
  have hz : observe d (x-y) = 0 := by rw [map_sub,h,sub_self]
  have he (n : ℕ) : ‖⟪EL (Iv (-(n:ℤ)) (2*n+1)) (x-y),x-y⟫_ℂ‖ = 0 := by
    rw [←emb_toMat]
    apply le_antisymm _ (norm_nonneg _)
    exact (test_apply (Limited.localMatrix le_rfl) _).trans_eq (by rw [hz,norm_zero,mul_zero])
  have hu := ((tendsto_EL_box (x-y)).inner (𝕜:=ℂ) (tendsto_const_nhds (x:=x-y))).norm
  simp_rw [he] at hu
  have hc := tendsto_nhds_unique hu tendsto_const_nhds
  exact inner_self_eq_zero.mp (norm_eq_zero.mp hc)

end Kpz.ModeExclusion.Quantum
