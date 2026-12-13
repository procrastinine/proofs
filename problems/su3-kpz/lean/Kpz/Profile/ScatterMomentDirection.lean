import Kpz.Profile.ScatterMomentContact
import Kpz.Profile.ScatterMomentCasimir
import Kpz.Profile.WaveContactBoundary

/-!
# A colour direction with quantitative separation of two rows

Testing the exchange equation on all colours simultaneously and
then averaging gives a colour with at least the predicted separation.
This suffices for estimates on the normalized physical spectra,
which are independent of the choice of nonzero colour.
-/

noncomputable section
open Matrix Kpz.CurrentBound Kpz.Lax Kpz.Rows.Gate Kpz.LaxFamily
open scoped Kronecker ComplexConjugate

namespace Kpz.Profile.Cut.Contact
open Scatter RectangleModule Optical

variable {ι κ β : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype β] [DecidableEq β] {n : ℕ} {g : LieAlg n}

lemma extend_tensor (f : Matrix ι ι ℂ →ₐ[ℂ] Matrix κ κ ℂ)
    (Q : Matrix ι ι ℂ) (T : Matrix β β ℂ) : extend β f (Q ⊗ₖ T) = f Q ⊗ₖ T := by
  have he (x y : β) : blkM (Q ⊗ₖ T) x y = T x y • Q := by
    ext i j
    simp only [blkM,Matrix.of_apply,kronecker_apply,Matrix.smul_apply,smul_eq_mul,mul_comm]
  ext ⟨i,x⟩ ⟨j,y⟩
  rw [extend_entry,he,map_smul,Matrix.smul_apply,smul_eq_mul,kronecker_apply,mul_comm]

lemma aux_spin_conjugate {U : Matrix ι ι ℂ} (hu : Uᴴ*U=1)
    (Q : Fin n → Matrix ι ι ℂ) (T : Fin n → Matrix β β ℂ) (c : ℂ) :
    (auxHom ι β U)ᴴ * spin Q T c * auxHom ι β U =
      spin (fun i => Uᴴ*Q i*U) T c := by
  have h : (auxHom ι β U)ᴴ * auxHom ι β U = 1 := by
    rw [conjTranspose_auxHom,←map_mul,hu,map_one]
  rw [spin,spin,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_one,h,Finset.mul_sum,Finset.sum_mul]
  simp only [auxHom_apply,conjTranspose_kronecker,←mul_kronecker_mul,conjTranspose_one,
    Matrix.one_mul,Matrix.mul_one]

variable [Nonempty ι]

lemma exists_direction (A : Rep g ι) (V : Rep g κ) (c : ℂ)
    (hn : 0 < n) (hv : 0 < V.cT) {U : Matrix (ι × ι) (ι × ι) ℂ} (hu : Uᴴ*U=1)
    {δ γ : ℝ}
    (he : let X := spin (firstSpin A) V.T c
          let Y := spin (lastSpin A) V.T c
          let W := auxHom (ι × ι) κ U
          δ^2*normalizedHS (X-Y)^2 ≤ (γ+δ^2)*normalizedHS (Wᴴ*X*W-Y)^2) :
    ∃ i, δ^2*(2*A.cT) ≤ (γ+δ^2)*normalizedHS (Uᴴ*firstSpin A i*U-lastSpin A i)^2 := by
  dsimp only at he
  rw [aux_spin_conjugate hu,spin_difference,spin_difference] at he
  simp_rw [norm_spin_single] at he
  by_contra! h
  have hi : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have h' := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => h i)
  rw [← Finset.mul_sum,← Finset.mul_sum] at h'
  linarith only [he,mul_lt_mul_of_pos_left h' hv]

variable {d a s : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d}

lemma spin_flatten (R : RectangleModule ι d a s) (hS : IsDefiningSU S)
    (ha : a ≤ d) (f : Matrix ι ι ℂ →ₐ[ℂ] Matrix κ κ ℂ) :
    flatten (f.mapMatrix R.centered) =
      spin (fun i => f ((R.aux S hS ha).T i)) S.V.T
        (((a:ℝ)*s/d - (s-(a:ℝ))/2:ℝ):ℂ) := by
  rw [←extend_flatten,←R.zof S hS ha,Zof,map_add,map_smul,map_smul,map_one,map_sum]
  simp only [spin,extend_tensor,Complex.ofReal_ofNat]

lemma ratio_aux (R : RectangleModule ι d a s) (hS : IsDefiningSU S) (ha : a ≤ d) :
    2*S.𝔤.Cadj*(R.aux S hS ha).cT = rowVariance d a s := by
  rw [hS.Cadj (Casimir.dimension_pos hS)]
  change 2*(d:ℝ)*(traceFactor d a s/2) = traceFactor d a s*d
  ring

theorem exchange_direction (R : RectangleModule ι d a s) (hS : IsDefiningSU S)
    (ha : a ≤ d) {u v : ℝ} {U : unitaryGroup (ι × ι) ℂ}
    (he : (R.evaluation ha).Exchanges (R.evaluation ha) u v U) :
    ∃ i, let Q := R.action (S.V.T i)
         (u-v)^2*(2*rowVariance d a s*S.V.cT) ≤
           (rowVariance d a s+(u-v)^2)*normalizedHS (U.valᴴ*auxHom ι ι Q*U.val-siteHom ι ι Q)^2 := by
  let A := R.aux S hS ha
  let c := (((a:ℝ)*s/d - (s-(a:ℝ))/2:ℝ):ℂ)
  let X := (auxHom ι ι).mapMatrix R.centered
  let Y := (siteHom ι ι).mapMatrix R.centered
  let W := auxHom (ι × ι) (Fin d) U.val
  have hu : U.valᴴ * U.val = 1 := UnitaryGroup.star_mul_self U
  have hw : Wᴴ * W = 1 := by
    unfold W
    rw [conjTranspose_auxHom,←map_mul,hu,map_one]
  have hx : TwoPoint X (halfWidth a s) :=
    extend_quadratic (R.centered_quadratic ha) (auxHom ι ι) conjTranspose_auxHom
  have hy : TwoPoint Y (halfWidth a s) :=
    extend_quadratic (R.centered_quadratic ha) (siteHom ι ι) conjTranspose_siteHom
  have hg : 0 ≤ rowVariance d a s :=
    mul_nonneg (traceFactor_nonneg S.two_le ha s) (by positivity)
  have hc : normalizedHS (flatten X*flatten Y-flatten Y*flatten X)^2 =
      rowVariance d a s*normalizedHS (flatten X-flatten Y)^2 := by
    unfold X Y
    rw [spin_flatten R hS ha,spin_flatten R hS ha,←ratio_aux R hS ha]
    exact commutator_ratio A S.V c
  have h := (exchange_flatten (X := X) (Y := Y) he.2).lower hw
    (by rw [flatten_adjoint,twoPoint_adjoint hx]) (by rw [flatten_adjoint,twoPoint_adjoint hy])
    (by rw [←map_mul,hx.square,map_smul,map_one])
    (by rw [←map_mul,hy.square,map_smul,map_one]) hg hc
  unfold X Y at h
  rw [spin_flatten R hS ha,spin_flatten R hS ha] at h
  have hr : A.cT = rowVariance d a s * S.V.cT :=
    (div_eq_iff S.cV_pos.ne').mp (fixedData_gamma R hS ha)
  obtain ⟨i,hi⟩ := exists_direction A S.V c (Casimir.dimension_pos hS) S.cV_pos
    (UnitaryGroup.star_mul_self U) (δ := u-v) (γ := rowVariance d a s) h
  rw [hr,←mul_assoc 2] at hi
  exact ⟨i,hi⟩

end Kpz.Profile.Cut.Contact
