import Kpz.YangianCorrected.RotorSmall

/-!
# Recovering commutation from quadratic observations

If only the adjoint action of a rotation can be observed, the tests control
products of two entries. In the quotient these products commute with one
another. Inserting a rotation and its inverse then reverses any product of
two entries. The exchange equation changes sign on just one side under
this reversal, so single entries at distinct rapidities commute as well.
-/

noncomputable section
open Matrix Finset
namespace Kpz.Yangian.Corrected.Fundamental
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- Average over the two indices of a matrix and its inverse. -/
def reversePair (R U : Block A) : A →ₗ[ℂ] A where
  toFun a := (2:ℂ)⁻¹ • ∑ i, ∑ j, R i j * a * U j i
  map_add' a b := by simp only [mul_add,add_mul,Finset.sum_add_distrib,smul_add]
  map_smul' c a := by
    simp only [mul_smul_comm,smul_mul_assoc,← Finset.smul_sum,RingHom.id_apply]
    exact smul_comm _ _ _

theorem reversePair_mul {R U : Block A} (hu : U*R = 1) {a b : A}
    (hc : ∀ i j, Commute (R i j*a) (b*U j i)) : reversePair R U (a*b) = b*a := by
  have h (i j : Fin 2) : R i j * (a*b) * U j i = b*(U j i*R i j)*a := by
    rw [← mul_assoc, mul_assoc (R i j*a),(hc i j).eq]
    simp only [mul_assoc]
  change (2:ℂ)⁻¹ • ∑ i, ∑ j, R i j * (a*b) * U j i = b*a
  simp only [h,← Finset.sum_mul,← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hd : ∑ j, ∑ i, U j i*R i j = (1:A)+1 := by
    simp only [← Matrix.mul_apply,hu,Fin.sum_univ_two,Matrix.one_apply_eq]
  rw [hd,mul_add,add_mul,mul_one,← two_smul ℂ,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

theorem commute_of_reverse {g : ℂ → Block A} (f : A →ₗ[ℂ] A)
    (hf : ∀ v w i j k l, f (g v i j*g w k l) = g w k l*g v i j)
    (he : ∀ v w i j k l, (v-w) • ⁅g v i j,g w k l⁆ =
      Complex.I • (g w k j*g v i l - g v k j*g w i l))
    {v w : ℂ} (hvw : v ≠ w) (i j k l : Fin 2) : Commute (g v i j) (g w k l) := by
  have symm (a b c d : Fin 2) : ⁅g v a b,g w c d⁆ = ⁅g w a b,g v c d⁆ := by
    apply smul_right_injective A (sub_ne_zero.mpr hvw)
    dsimp only
    rw [he,← neg_sub w v,neg_smul,he,← smul_neg,neg_sub]
  have hc := symm k j i l
  rw [Ring.lie_def,Ring.lie_def] at hc
  have hr : g v i l*g w k j-g w i l*g v k j = g w k j*g v i l-g v k j*g w i l := by
    exact sub_eq_sub_iff_add_eq_add.mpr (by linear_combination (norm:=abel) hc)
  have h := congrArg f (he v w i j k l)
  rw [Ring.lie_def,map_smul,map_sub,hf,hf,map_smul,map_sub,hf,hf,hr,← he,Ring.lie_def] at h
  have h' := smul_right_injective A (sub_ne_zero.mpr hvw) h
  apply sub_eq_zero.mp
  apply (smul_eq_zero.mp (show (2:ℂ) • (g v i j*g w k l-g w k l*g v i j) = 0 by
    rw [two_smul]; nth_rw 1 [← h']
    abel)).resolve_left
  norm_num

omit [Algebra ℂ A] in
/-- Commutation with every entry of the inverse implies commutation
with the original entries. -/
theorem commute_of_inverse {R U : Block A} (hu : U*R = 1) (hr : R*U = 1)
    {x : A} (hc : ∀ i j, Commute x (U i j)) (i j : Fin 2) : Commute x (R i j) := by
  have h : scalar x*U = U*scalar x := by
    ext1 a b
    rw [scalar_mul,mul_scalar,(hc a b).eq]
  have h' : scalar x*R = R*scalar x := by
    calc scalar x*R = R*(U*scalar x)*R := by rw [← mul_assoc,hr,one_mul]
      _ = R*scalar x := by rw [← h,mul_assoc,mul_assoc,hu,mul_one]
  have := congrFun (congrFun h' i) j
  rwa [scalar_mul,mul_scalar] at this

theorem map_exchange {B : Type*} [Ring B] [Algebra ℂ B] (f : A →ₐ[ℂ] B)
    (v w : ℂ) (a b c d e r : A) (he : (v-w) • ⁅a,b⁆ = Complex.I • (c*d-e*r)) :
    (v-w) • ⁅f a,f b⁆ = Complex.I • (f c*f d-f e*f r) := by
  have h := congrArg f he
  simp only [Ring.lie_def,map_smul,map_mul,map_sub] at h ⊢
  exact h

theorem commute_of_products {g : ℂ → Block A}
    (hu : sharp (g (-Complex.I))*g 0 = 1) (hr : g 0*sharp (g (-Complex.I)) = 1)
    (hp : ∀ u v w z i j k l a d m n, Commute (g u i j*g v k l) (g w a d*g z m n))
    (he : ∀ v w i j k l, (v-w) • ⁅g v i j,g w k l⁆ =
      Complex.I • (g w k j*g v i l - g v k j*g w i l))
    (w : ℂ) (i j k l : Fin 2) : Commute (g w i j) (g 0 k l) := by
  have hf (v z : ℂ) (a d m n : Fin 2) :
      reversePair (g 0) (sharp (g (-Complex.I))) (g v a d*g z m n) = g z m n*g v a d := by
    refine reversePair_mul hu (fun s t => ?_)
    have h₁ (u r : Fin 2) : Commute (g 0 s t*g v a d) (g z m n*g (-Complex.I) u r) :=
      hp _ _ _ _ _ _ _ _ _ _ _ _
    rw [sharp_apply]
    fin_cases t <;> fin_cases s <;> simp only [Fin.zero_eta,Fin.mk_one,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.of_apply,Matrix.cons_val',Matrix.cons_val_fin_one,mul_neg] <;> first | exact h₁ _ _ | exact (h₁ _ _).neg_right
  have hc := @commute_of_reverse _ _ _ g _ hf he
  by_cases hw : w = 0
  · rw [hw]
    refine commute_of_inverse hu hr ?_ k l
    intro a b
    have ht (u r : Fin 2) := hc (v:=0) (w:=-Complex.I) (by simp) i j u r
    rw [sharp_apply]
    fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta,Fin.mk_one,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.of_apply,Matrix.cons_val',Matrix.cons_val_fin_one] <;> first | exact ht _ _ | exact (ht _ _).neg_right
  · exact hc hw i j k l

end Kpz.Yangian.Corrected.Fundamental
