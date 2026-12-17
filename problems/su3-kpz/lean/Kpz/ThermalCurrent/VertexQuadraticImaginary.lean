import Kpz.ThermalCurrent.VertexQuadraticIsotype

/-!
# Spin loss before partial trace

For a unitary R the commutators with R and its adjoint have equal
Hilbert–Schmidt norm. Thus the imaginary part of the commutator is
enough to give a lower bound, even for a non-Hermitian test operator.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

namespace Quadratic

variable (P : Quadratic V α s h)


open Kpz.ThermalRegister Kpz.ThermalRegister.Casimir

variable {M : Fin N → Mat α}

open Kpz.Profile.Scatter.Gap

def kick (u : ℝ) : Mat α →ₗ[ℂ] PairM α (Fin d) :=
  adM (P.gate u).R ∘ₗ (auxHom α (Fin d)).toLinearMap

def total (a : Fin N) := P.T a ⊗ₖ (1 : Mat (Fin d)) + siteR V a

lemma total_herm (a : Fin N) : (P.total a)ᴴ = P.total a := by
  simp [total,conjTranspose_kronecker,siteR,P.hermT,V.herm]

lemma total_ad (a : Fin N) (Z : Mat α) :
    auxHom α (Fin d) (adM (P.T a) Z) = adM (P.total a) (auxHom α _ Z) := by
  simp only [total,siteR,auxHom_apply,ad_apply,sub_kron,Matrix.add_mul,Matrix.mul_add,
    ← mul_kronecker_mul,one_mul,mul_one,add_sub_add_right_eq_sub]

lemma kick_maps (u : ℝ) : P.MapsSpin P.total (P.kick u) := by
  intro a Z
  change adM (P.gate u).R (auxHom α (Fin d) (adM (P.T a) Z)) =
    adM (P.total a) (adM (P.gate u).R (auxHom α _ Z))
  rw [P.total_ad]
  exact ad_comm (P.rotate u a).eq _

lemma normalized_L (u : ℝ) : P.L u = (r s h u:ℂ) • (P.gate u).R := by
  have ht : (r s h u:ℂ) ≠ 0 := by exact_mod_cast (r_pos s P.pos u).ne'
  exact (smul_inv_smul₀ ht (P.L u)).symm

private lemma conjugate_hn {R : Mat α} (hr : Rᴴ * R = 1) (Z : Mat α) :
    hn (adM Rᴴ Z) = hn (adM R Z) := by
  have hr' := mul_eq_one_comm.mp hr
  have h : Rᴴ * Rᴴᴴ = 1 := by rw [conjTranspose_conjTranspose,hr]
  have he : adM Rᴴ Z = -(Rᴴ * adM R Z * Rᴴ) := by
    rw [ad_apply,ad_apply,Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc,hr,one_mul,
      Matrix.mul_assoc Rᴴ,Matrix.mul_assoc Z R,hr',mul_one,neg_sub]
  rw [he,hn_neg,hn_mul_unitary_right h,hn_mul_unitary_left hr']

def skewPart (u : ℝ) := (u:ℂ) • P.W - P.Y

lemma L_difference (u : ℝ) :
    P.L u - (P.L u)ᴴ = (2*Complex.I) • P.skewPart u := by
  have he : P.L u = (u:ℂ)^2 • 1 + P.C + Complex.I • P.skewPart u := by
    unfold L C skewPart
    module
  rw [he,conjTranspose_add,conjTranspose_add,conjTranspose_smul,conjTranspose_one,P.hermC,
    conjTranspose_smul,show (P.skewPart u)ᴴ = P.skewPart u by simp [skewPart,P.hermW,P.hermY]]
  simp only [star_pow,Complex.star_def,Complex.conj_ofReal,Complex.conj_I]
  module

theorem skew_hn [NeZero d] [Nonempty α] (u : ℝ) (Z : Mat α) :
    hn (adM (P.skewPart u) (auxHom α _ Z)) ≤ r s h u * hn (P.kick u Z) := by
  let X := auxHom α (Fin d) Z
  have he := P.L_difference u
  rw [P.normalized_L,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    ← smul_sub] at he
  have hq := sub_hn (adM X (P.gate u).R) (adM X (P.gate u).Rᴴ)
  have hh := congrArg hn (congrArg (adM X) he)
  rw [map_smul,map_sub,map_smul,hn_smul,hn_smul,norm_mul,Complex.norm_I,mul_one,
    show ‖(2:ℂ)‖ = 2 from by norm_num,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (r_pos s P.pos u)] at hh
  rw [ad_skew (P.skewPart u),hn_neg]
  change hn (adM X (P.skewPart u)) ≤ r s h u * hn (adM (P.gate u).R X)
  rw [ad_skew (P.gate u).R,hn_neg]
  have hi : hn (adM X (P.gate u).Rᴴ) = hn (adM X (P.gate u).R) := by
    rw [ad_skew,hn_neg,conjugate_hn (P.gate u).unit_left,ad_skew,hn_neg]
  rw [hi] at hq
  linarith [mul_le_mul_of_nonneg_left hq (r_pos s P.pos u).le]

lemma skew_ad (u : ℝ) (Z : Mat α) :
    adM (P.skewPart u) (auxHom α _ Z) =
      coupling V (fun a => adM (P.moment u a) Z) := by
  have he : P.skewPart u = coupling V (P.moment u) + ((u:ℂ)*(h/2:ℂ)) • 1 := by
    simp only [skewPart,W,Y,shift,coupling,moment,sub_kron,smul_kronecker,
      Finset.sum_sub_distrib,← Finset.smul_sum]
    module
  rw [he,auxHom_apply,← ad_coupling,ad_apply,ad_apply,Matrix.add_mul,Matrix.mul_add,
    Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,add_sub_add_right_eq_sub]

variable [NeZero d] [Nonempty α]

theorem kick_gap (hn' : 0 < N) (hv : 0 < V.cT) {u : ℝ}
    (hu : 4*N*curvature V*(width s h)^2 ≤ u^2 * G.Cadj)
    {X : Mat α} (hx : X ∈ P.isotype) :
    d*V.cT*(u^2*G.Cadj)*hn X^2 ≤ 12*(r s h u)^2*hn (P.kick u X)^2 := by
  refine (P.kick_maps u).lift P.total_herm hn' ?_ hx
  intro M hm
  have hb := mul_le_mul_of_nonneg_left (hm.gap hv hu)
    (show 0 ≤ (d:ℝ)*V.cT from by positivity)
  rw [← mul_assoc] at hb
  refine hb.trans ?_
  rw [← mul_assoc,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  have hd := pow_le_pow_left₀ (hn_nonneg _) (P.skew_hn u (M b)) 2
  rw [P.skew_ad,coupling_hn,mul_pow] at hd
  change (d:ℝ)*V.cT * Casimir.energy (P.moment u) (M b) ≤ _ at hd
  linarith

end Quadratic
end Kpz.ThermalCurrent
