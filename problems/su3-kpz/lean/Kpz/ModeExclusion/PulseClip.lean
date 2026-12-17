import Kpz.ModeExclusion.PulseFourth
import Kpz.ModeExclusion.PulseTest
import Kpz.ThermalState.Order

/-!
# From fourth moments to bounded tests

For the normalized matrix A = X/K we use the test Y = A(1+A†A)⁻¹.
It is a contraction. Since X−KY = K⁻¹YX†X, a bound on the fourth
moment suffices to control the resulting pairing error.
-/
noncomputable section

open Matrix Finset Filter Topology Kpz.Rows Kpz.Setting Kpz.Lax Kpz.ThermalState
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Cut
open scoped Matrix.Norms.L2Operator InnerProductSpace
namespace Kpz.ModeExclusion.Quantum
variable {d L m : ℕ} [NeZero d] {x y z : Hs d} {K : ℝ}

open Kpz.CurrentBound Microscopic Kpz.Fibre
variable {b j : ℤ} {i k : ℕ} {X Y Z : Obs d L}


open scoped MatrixOrder ComplexOrder
open Real

omit [NeZero d] in
private lemma resolvent_order (A : Obs d L) :
    Aᴴ * A ≤ (1+Aᴴ*A)ᴴ * (1+Aᴴ*A) := by
  have h₁ : 0 ≤ Aᴴ * A := star_mul_self_nonneg A
  have h₂ : 0 ≤ (Aᴴ * A)ᴴ * (Aᴴ * A) := star_mul_self_nonneg _
  rw [conjTranspose_mul,conjTranspose_conjTranspose] at h₂
  rw [conjTranspose_add,conjTranspose_one,conjTranspose_mul,conjTranspose_conjTranspose,
    Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one]
  exact le_trans (le_add_of_nonneg_left zero_le_one) (le_add_of_nonneg_right (add_nonneg h₁ h₂))

omit [NeZero d] in
private lemma resolvent_unit (A : Obs d L) :
    ∃ Y : Obs d L, ‖Y‖ ≤ 1 ∧ Y*(1+Aᴴ*A) = A := by
  obtain ⟨U,hU⟩ := (Matrix.PosDef.one.add_posSemidef
    (Matrix.posSemidef_conjTranspose_mul_self A)).isUnit
  let R := (↑U⁻¹ : Obs d L)
  have h₁ : (1+Aᴴ*A)*R = 1 := hU ▸ U.mul_inv
  have h₂ : R*(1+Aᴴ*A) = 1 := hU ▸ U.inv_mul
  refine ⟨A*R,?_,by rw [Matrix.mul_assoc,h₂,Matrix.mul_one]⟩
  have h₃ := star_left_conjugate_le_conjugate (resolvent_order A) R
  rw [Matrix.star_eq_conjTranspose,← Matrix.mul_assoc,←Matrix.conjTranspose_mul,
    Matrix.mul_assoc,← Matrix.mul_assoc Rᴴ _ (1+Aᴴ*A),←Matrix.conjTranspose_mul,
    Matrix.mul_assoc,h₁,conjTranspose_one,Matrix.one_mul] at h₃
  have h₄ := ThermalState.norm_of_upper (star_mul_self_nonneg (A*R)) zero_le_one
    (by rw [one_smul];exact h₃)
  rw [star_eq_conjTranspose,Matrix.l2_opNorm_conjTranspose_mul_self] at h₄
  nlinarith [norm_nonneg (A*R)]

omit [NeZero d] in
lemma test_matrix (X : Obs d L) (hK : 0 < K) :
    ∃ Y : Obs d L, ‖Y‖ ≤ 1 ∧ X - (K:ℂ) • Y = (K:ℂ)⁻¹ • (Y * (Xᴴ*X)) := by
  let A := (K:ℂ)⁻¹ • X
  obtain ⟨Y,hY,he⟩ := resolvent_unit A
  refine ⟨Y,hY,?_⟩
  have hk : (K:ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  have hx := congrArg ((K:ℂ) • ·) he
  dsimp only [A] at hx
  rw [Matrix.mul_add,Matrix.mul_one,conjTranspose_smul,star_inv₀,Complex.star_def,Complex.conj_ofReal,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_smul,smul_add,
    smul_inv_smul₀ hk,smul_inv_smul₀ hk] at hx
  exact sub_eq_of_eq_add' hx.symm

lemma test_pair (X : Obs d L) (b : ℤ) (z : Hs d) (hK : 0 < K) :
    ‖⟪emb b L X,z⟫_ℂ‖ ≤ K*‖observe d z‖ + K⁻¹*‖emb b L (Xᴴ*X)‖*‖z‖ := by
  obtain ⟨Y,hY,he⟩ := test_matrix X hK
  have h₁ : ‖emb b L X - (K:ℂ) • emb b L Y‖ ≤ K⁻¹*‖emb b L (Xᴴ*X)‖ := by
    rw [←emb_smul,←emb_sub,he,emb_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hK,norm_emb,norm_emb]
    refine mul_le_mul_of_nonneg_left ((Experiment.nrmA_mul_left_le _ _).trans
      (mul_le_of_le_one_left ?_ hY)) (by positivity)
    rw [←norm_emb b]
    exact norm_nonneg _
  let y : Test d := ⟨emb b L Y,Limited.localMatrix hY⟩
  have h₂ : ‖⟪emb b L Y,z⟫_ℂ‖ ≤ ‖observe d z‖ := (observe d z).norm_coe_le_norm y
  calc
    _ = ‖⟪(K:ℂ) • emb b L Y,z⟫_ℂ + ⟪emb b L X - (K:ℂ) • emb b L Y,z⟫_ℂ‖ := by
      rw [inner_sub_left,add_sub_cancel]
    _ ≤ _ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))))
      rw [inner_smul_left,norm_mul,RCLike.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hK]
      exact mul_le_mul_of_nonneg_left h₂ hK.le

end Kpz.ModeExclusion.Quantum
