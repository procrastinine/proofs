module

public import Kpz.Profile.WaveUniformVolume
public import Kpz.Profile.WaveUniformReadout

/-!
# The logarithmic stretch of a product

Compress a product to a pair of frames. If its determinant is
nonzero, the second factor maps the input frame injectively to
a new subspace. Inserting an orthonormal basis of that subspace
splits the determinant into two smaller determinants. Comparing
their leading products and summing by parts gives the triangle
inequality for the Euclidean norm of the logarithmic stretches.
-/

@[expose] public section

noncomputable section

open Matrix Real Set
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace Kpz.Profile.UniformColour.Certificate.Angular

variable {n k : ℕ} {A B : SquareMatrix n} {f g l : ℕ → ℝ}

private lemma insert_frame {Y : Matrix (Fin k) (Fin n) ℂ} {X : Matrix (Fin n) (Fin k) ℂ}
    (h : (Y * X).det ≠ 0) :
    ∃ T : Matrix (Fin n) (Fin k) ℂ, Tᴴ * T = 1 ∧ T * (Tᴴ * X) = X := by
  have hi : Function.Injective (Y*X).mulVec := Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
  have hx : Function.Injective X.mulVec := by
    intro a b he
    apply hi
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,he]
  obtain ⟨d,_,T,V,hT,_,he⟩ :=
    rectangular_singular (Matrix.PosDef.conjTranspose_mul_self _ hx)
  refine ⟨T,hT,?_⟩
  rw [he]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc T Tᴴ,hT,Matrix.mul_one]

lemma Singular.compress_product (ha : Singular A f) (hb : Singular B g) (hk : k ≤ n)
    {L : Matrix (Fin k) (Fin n) ℂ} {M : Matrix (Fin n) (Fin k) ℂ}
    (hl : ‖L‖ ≤ 1) (hm : ‖M‖ ≤ 1) :
    ‖(L * (A * B) * M).det‖ ≤
      exp (∑ i ∈ Finset.range k, f i) * exp (∑ i ∈ Finset.range k, g i) := by
  rw [← Matrix.mul_assoc,Matrix.mul_assoc _ B M]
  by_cases he : (L*A * (B*M)).det = 0
  · rw [he,norm_zero]; positivity
  obtain ⟨T,hT,ht⟩ := insert_frame he
  have h₁ := isometry_norm hT
  have h₂ := (Matrix.l2_opNorm_conjTranspose T).trans_le h₁
  rw [← ht,← Matrix.mul_assoc,← Matrix.mul_assoc Tᴴ,det_mul,norm_mul]
  exact mul_le_mul (ha.contract hk hl h₁) (hb.contract hk h₂ hm)
    (norm_nonneg _) (Real.exp_pos _).le

lemma Singular.prefix (ha : Singular A f) (hb : Singular B g) (hc : Singular (A*B) l)
    (hk : k ≤ n) :
    ∑ i ∈ Finset.range k, l i ≤ ∑ i ∈ Finset.range k, (f i+g i) := by
  obtain ⟨L,M,hl,hm,he⟩ := hc.attained hk
  rw [← Real.exp_le_exp,← he,Finset.sum_add_distrib,Real.exp_add]
  exact ha.compress_product hb hk hl hm

lemma Singular.add_total (ha : Singular A f) (hb : Singular B g) (hc : Singular (A*B) l) :
    ∑ i ∈ Finset.range n, l i = ∑ i ∈ Finset.range n, (f i+g i) := by
  rw [← Real.exp_eq_exp,← hc.total,Finset.sum_add_distrib,Real.exp_add,← ha.total,
    ← hb.total,det_mul,norm_mul]

def stretchSq (A : SquareMatrix n) := ∑ i ∈ Finset.range n, (logarithms A i)^2

lemma stretchSq_nonneg (A : SquareMatrix n) : 0 ≤ stretchSq A :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma stretch_triangle (ha : A.det ≠ 0) (hb : B.det ≠ 0) :
    √(stretchSq (A*B)) ≤ √(stretchSq A) + √(stretchSq B) := by
  have h := canonical ha
  have h' := canonical hb
  have hc := canonical (A := A*B) (by rw [det_mul]; exact mul_ne_zero ha hb)
  have he := compare_partial hc.sorted (g := fun i => logarithms A i + logarithms B i)
    (fun _ hk => h.prefix h' hc hk) (h.add_total h' hc)
  simp only [mul_add,Finset.sum_add_distrib] at he
  have hu := he.trans (add_le_add
    (Real.sum_mul_le_sqrt_mul_sqrt (Finset.range n) (logarithms (A*B)) (logarithms A))
    (Real.sum_mul_le_sqrt_mul_sqrt (Finset.range n) (logarithms (A*B)) (logarithms B)))
  change stretchSq (A*B) ≤ √(stretchSq (A*B))*√(stretchSq A) +
    √(stretchSq (A*B))*√(stretchSq B) at hu
  rcases (Real.sqrt_nonneg (stretchSq (A*B))).eq_or_lt with hz|hp
  · rw [← hz]; positivity
  apply le_of_mul_le_mul_left _ hp
  rw [← sq,Real.sq_sqrt (stretchSq_nonneg _),mul_add]
  exact hu

end Kpz.Profile.UniformColour.Certificate.Angular
