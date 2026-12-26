import Kpz.ThermalRegister.CutProjection

/-!
# The mean over one factor of a product

For a Gibbs state on the second factor, the mean over this factor sends a
matrix on the product to a matrix on the first factor. It respects
multiplication by matrices on the first factor, it does not increase the
norm, and it preserves the expectation in a product state.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.ThermalTransport
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.ThermalCorrected

variable {β γ : Type} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
  (K : Matrix γ γ ℂ) (t : ℝ)

/-- The mean over the second factor in the Gibbs state of K. -/
def productMean : Matrix (β × γ) (β × γ) ℂ →ₗ[ℂ] Matrix β β ℂ where
  toFun X := Matrix.of fun i j => gibbs K t (X.submatrix (fun k => (i,k)) (fun k => (j,k)))
  map_add' X Y := by
    ext i j
    exact gibbs_add K _ _ t
  map_smul' c X := by
    ext i j
    exact gibbs_smul K _ t c

theorem productMean_apply (X : Matrix (β × γ) (β × γ) ℂ) (i j : β) :
    productMean K t X i j = gibbs K t (X.submatrix (fun k => (i,k)) (fun k => (j,k))) := rfl

theorem productMean_left (B : Matrix β β ℂ) (X : Matrix (β × γ) (β × γ) ℂ) :
    productMean K t (auxHom β γ B*X) = B*productMean K t X := by
  ext i j
  have h : (auxHom β γ B*X).submatrix (fun k => (i,k)) (fun k => (j,k)) =
      ∑ m, B i m•X.submatrix (fun k => (m,k)) (fun k => (j,k)) := by
    ext k l
    rw [Matrix.submatrix_apply,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.sum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_eq_single k]
    · simp [auxHom_apply,kronecker_apply]
    · intro b _ hb
      simp [auxHom_apply,kronecker_apply,Matrix.one_apply,Ne.symm hb]
    · exact fun h => absurd (mem_univ _) h
  rw [productMean_apply,h,gibbs_sum,Matrix.mul_apply]
  exact Finset.sum_congr rfl fun m _ => gibbs_smul K _ t _

theorem productMean_right (B : Matrix β β ℂ) (X : Matrix (β × γ) (β × γ) ℂ) :
    productMean K t (X*auxHom β γ B) = productMean K t X*B := by
  ext i j
  have h : (X*auxHom β γ B).submatrix (fun k => (i,k)) (fun k => (j,k)) =
      ∑ m, B m j•X.submatrix (fun k => (i,k)) (fun k => (m,k)) := by
    ext k l
    rw [Matrix.submatrix_apply,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.sum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_eq_single l]
    · simp [auxHom_apply,kronecker_apply,mul_comm]
    · intro b _ hb
      simp [auxHom_apply,kronecker_apply,Matrix.one_apply,hb]
    · exact fun h => absurd (mem_univ _) h
  rw [productMean_apply,h,gibbs_sum,Matrix.mul_apply]
  exact Finset.sum_congr rfl fun m _ => (gibbs_smul K _ t _).trans (mul_comm _ _)

theorem productMean_star (h : Kᴴ = K) (X : Matrix (β × γ) (β × γ) ℂ) :
    productMean K t Xᴴ = (productMean K t X)ᴴ := by
  ext i j
  exact (gibbs_star K (X.submatrix (fun k => (j,k)) (fun k => (i,k))) t h).symm

variable [Nonempty γ]

theorem productMean_one (h : Kᴴ = K) : productMean K t (1 : Matrix (β × γ) (β × γ) ℂ) = 1 := by
  ext i j
  rw [productMean_apply]
  by_cases hij : i = j
  · subst hij
    have : (1 : Matrix (β × γ) (β × γ) ℂ).submatrix (fun k => (i,k)) (fun k => (i,k)) = 1 := by
      ext k l
      simp [Matrix.one_apply]
    rw [this,gibbs_one K t h,Matrix.one_apply_eq]
  · have : (1 : Matrix (β × γ) (β × γ) ℂ).submatrix (fun k => (i,k)) (fun k => (j,k)) = 0 := by
      ext k l
      simp [Matrix.one_apply,hij]
    rw [this,gibbs_zero_matrix,Matrix.one_apply_ne hij]

theorem productMean_aux (h : Kᴴ = K) (B : Matrix β β ℂ) : productMean K t (auxHom β γ B) = B := by
  have := productMean_left K t B (1 : Matrix (β × γ) (β × γ) ℂ)
  rwa [Matrix.mul_one,productMean_one K t h,Matrix.mul_one] at this

/-- The inclusion of the second factor along a vector of the first one. -/
def alongVector (γ : Type) [Fintype γ] [DecidableEq γ] (w : β → ℂ) : Matrix (β × γ) γ ℂ :=
  Matrix.of fun p l => if p.2 = l then w p.1 else 0

theorem alongVector_norm (w : EuclideanSpace ℂ β) : ‖alongVector γ w‖ ≤ ‖w‖ := by
  have h : (alongVector γ w)ᴴ*alongVector γ w = ((‖w‖^2:ℝ):ℂ)•(1 : Matrix γ γ ℂ) := by
    ext k l
    rw [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.smul_apply,Matrix.one_apply,EuclideanSpace.norm_sq_eq]
    by_cases hk : k = l
    · subst hk
      simp only [alongVector,Matrix.conjTranspose_apply,Matrix.of_apply,ite_true,smul_eq_mul,mul_one,Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single k (fun b _ hb => by simp [hb]) (fun h => absurd (mem_univ _) h)]
      simp only [ite_true]
      exact (Complex.conj_mul' (w i)).trans (by push_cast; rfl)
    · rw [ite_eq_right hk,smul_zero]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun b _ => ?_
      simp only [alongVector,Matrix.conjTranspose_apply,Matrix.of_apply]
      by_cases hb : b = k
      · subst hb
        rw [ite_eq_right hk,mul_zero]
      · rw [ite_eq_right hb,star_zero,zero_mul]
  have h₁ := Matrix.l2_opNorm_conjTranspose_mul_self (alongVector γ w)
  rw [h,norm_smul,norm_one,mul_one,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] at h₁
  nlinarith [norm_nonneg (alongVector γ w),norm_nonneg w]

/-- The mean does not increase the norm. -/
theorem productMean_norm (h : Kᴴ = K) (X : Matrix (β × γ) (β × γ) ℂ) : ‖productMean K t X‖ ≤ ‖X‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  let w : EuclideanSpace ℂ β := Matrix.toEuclideanCLM (n:=β) (𝕜:=ℂ) (productMean K t X) v
  change ‖w‖ ≤ ‖X‖*‖v‖
  have h₁ : ((‖w‖^2:ℝ):ℂ) = gibbs K t ((alongVector γ w)ᴴ*X*alongVector γ v) := by
    have h₂ : (alongVector γ w)ᴴ*X*alongVector γ v =
        ∑ i, ∑ j, (star (w i)*v j)•X.submatrix (fun k => (i,k)) (fun k => (j,k)) := by
      ext k l
      rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_comm' (t':=univ) (s':=fun _ => univ) (by simp)]
      simp only [Matrix.sum_apply]
      rw [Finset.sum_comm (γ:=β)]
      rw [Finset.sum_eq_single l]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single k]
        · simp [alongVector]
          ring
        · intro b _ hb
          simp [alongVector,hb]
        · exact fun h => absurd (mem_univ _) h
      · intro b _ hb
        simp [alongVector,hb]
      · exact fun h => absurd (mem_univ _) h
    rw [h₂,gibbs_sum]
    simp only [gibbs_sum,gibbs_smul]
    have h₃ : ((‖w‖^2:ℝ):ℂ) = ∑ i, star (w i)*w i := by
      rw [EuclideanSpace.norm_sq_eq,Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact ((Complex.conj_mul' (w i)).trans (by push_cast; rfl)).symm
    rw [h₃]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h₄ : w i = ∑ j, productMean K t X i j*v j := rfl
    refine (congrArg (star (w i)*·) h₄).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [productMean_apply]
    ring
  have h₂ : ‖w‖^2 ≤ ‖w‖*‖X‖*‖v‖ := by
    have h₃ := norm_gibbs_le K ((alongVector γ w)ᴴ*X*alongVector γ v) t h
    rw [← h₁,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] at h₃
    refine h₃.trans ((Matrix.l2_opNorm_mul _ _).trans ?_)
    refine mul_le_mul ((Matrix.l2_opNorm_mul _ _).trans ?_) (alongVector_norm v) (norm_nonneg _) (by positivity)
    rw [Matrix.l2_opNorm_conjTranspose]
    exact mul_le_mul_of_nonneg_right (alongVector_norm w) (norm_nonneg _)
  by_cases hw : ‖w‖ = 0
  · rw [hw]
    positivity
  · have := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
    nlinarith

/-- The expectation in a product state. -/
theorem gibbs_product [Nonempty β] (L : Matrix β β ℂ) (hL : Lᴴ = L) (h : Kᴴ = K) (X : Matrix (β × γ) (β × γ) ℂ) :
    gibbs (auxHom β γ L+siteHom β γ K) t X = gibbs L t (productMean K t X) := by
  have hc : Commute (auxHom β γ L) (siteHom β γ K) := by
    rw [Commute,SemiconjBy,auxHom_apply,siteHom_apply,← mul_kronecker_mul,← mul_kronecker_mul,Matrix.one_mul,
      Matrix.mul_one,Matrix.one_mul,Matrix.mul_one]
  have hw : ThermalState.weight (auxHom β γ L+siteHom β γ K) t = auxHom β γ (ThermalState.weight L t)*siteHom β γ (ThermalState.weight K t) := by
    rw [← weight_hom,← weight_hom,ThermalState.weight,ThermalState.weight,ThermalState.weight,neg_add,smul_add]
    exact Matrix.exp_add_of_commute _ _ ((hc.neg_left.neg_right.smul_left t).smul_right t)
  have ht (Y : Matrix (β × γ) (β × γ) ℂ) : trace (siteHom β γ (ThermalState.weight K t)*Y) =
      partition K t*trace (productMean K t Y) := by
    rw [Matrix.trace,Fintype.sum_prod_type,Matrix.trace,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = _*(gibbs K t _)
    rw [gibbs,mul_div_cancel₀ _ (partition_ne_zero K t h),Matrix.trace]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.diag_apply,Matrix.diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.mul_apply,
      Finset.sum_eq_single i]
    · simp [siteHom_apply,kronecker_apply]
    · intro b _ hb
      simp [siteHom_apply,kronecker_apply,Matrix.one_apply,Ne.symm hb]
    · exact fun h => absurd (mem_univ _) h
  have hp : partition (auxHom β γ L+siteHom β γ K) t = partition K t*partition L t := by
    have := ht (auxHom β γ (ThermalState.weight L t))
    rw [productMean_aux K t h] at this
    rw [partition,hw,trace_mul_comm,this]
    rfl
  have hs : siteHom β γ (ThermalState.weight K t)*auxHom β γ (ThermalState.weight L t) = auxHom β γ (ThermalState.weight L t)*siteHom β γ (ThermalState.weight K t) := by
    rw [auxHom_apply,siteHom_apply,← mul_kronecker_mul,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,
      Matrix.one_mul,Matrix.mul_one]
  rw [gibbs,hp,hw,← hs,Matrix.mul_assoc,ht,productMean_left,gibbs,mul_div_mul_left _ _ (partition_ne_zero K t h)]

end Kpz.ThermalCorrected
