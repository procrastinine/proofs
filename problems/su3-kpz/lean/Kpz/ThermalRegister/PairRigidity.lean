import Kpz.ThermalCurrent.VertexGenerator
import Kpz.ThermalRegister.Crossing
import Kpz.Yangian.CasimirShift

/-!
# Scalar commutant of a pair at a regular rapidity

Commutation with the diagonal action implies commutation with the
tensor Casimir. The remaining level-one relation is then a commutator
equation with a spectral parameter of nonzero real part.
This argument allows multiplicities in the decomposition of the tensor product.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.ThermalCurrent
open scoped Kronecker ComplexOrder

namespace Kpz.ThermalRegister

variable {N : ℕ} {G : LieAlg N}
   {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
   {A : Rep G α} {B : Rep G β} {z : ℂ}
   {U W : PairM α β}

open Kpz.CurrentBound

lemma commute_coupling [Nonempty α] [Nonempty β]
    (h : ∀ a, Commute W (siteL A a + siteR B a)) :
    Commute W (pairX A B) := by
  have he (a) : (siteL A a + siteR B a) * (siteL A a + siteR B a) =
      auxHom α β (A.T a * A.T a) + siteHom α β (B.T a * B.T a) +
      (A.T a ⊗ₖ B.T a) + (A.T a ⊗ₖ B.T a) := by
    simp only [siteL,siteR,Matrix.add_mul,Matrix.mul_add,← mul_kronecker_mul,
      Matrix.mul_one,Matrix.one_mul,auxHom_apply,siteHom_apply]
    abel
  have hk := Commute.sum_right univ _ _ fun a _ => (h a).mul_right (h a)
  simp only [he,Finset.sum_add_distrib,← map_sum,generator_casimir,map_smul,map_one] at hk
  have hz : Commute W ((((N:ℝ) * A.cT:ℝ):ℂ) • 1 + (((N:ℝ) * B.cT:ℝ):ℂ) • 1) :=
    ((Commute.one_right _).smul_right _).add_right ((Commute.one_right _).smul_right _)
  rw [add_assoc] at hk
  have hd : Commute W (pairX A B + pairX A B) := by
    simpa only [pairX,Commute,SemiconjBy,add_sub_cancel_left] using hk.sub_right hz
  rw [show pairX A B = (2:ℂ)⁻¹ • (pairX A B + pairX A B) by module]
  exact hd.smul_right _

lemma pair_gap {ι : Type*} [Fintype ι] [DecidableEq ι] {X D : Mat ι}
    (hx : Xᴴ = X) (hz : z.re ≠ 0)
    (h : z • D + (-Complex.I / 2) • (X * D - D * X) = 0) : D = 0 := by
  have ht := congrArg Matrix.conjTranspose h
  have hi : star (-Complex.I / 2) = Complex.I / 2 := by simp
  rw [conjTranspose_add,conjTranspose_smul,conjTranspose_smul,hi,
    conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,hx,conjTranspose_zero] at ht
  have he : (z + star z) • (Dᴴ * D) +
      (-Complex.I / 2) • (X * (Dᴴ * D) - (Dᴴ * D) * X) = 0 := by
    have hr := congrArg (Dᴴ * ·) h
    have hl := congrArg (· * D) ht
    simp only [mul_add,add_mul,mul_sub,sub_mul,smul_mul_assoc,mul_smul_comm,
      mul_zero,zero_mul,mul_assoc] at hr hl ⊢
    linear_combination (norm := module) hr + hl
  have heq := congrArg Matrix.trace he
  rw [trace_add,trace_smul,trace_smul,trace_sub,trace_mul_comm X,sub_self,smul_zero,
    add_zero,trace_zero,smul_eq_mul] at heq
  have hn : z + star z ≠ 0 := by
    intro hm
    have hh := congrArg Complex.re hm
    simp at hh
    exact hz (by linarith)
  exact trace_conjTranspose_mul_self_eq_zero_iff.mp ((mul_eq_zero.mp heq).resolve_left hn)

lemma reduce_order {X L : PairM α β} (hx : Commute W X)
    (h : Commute W (z • L + (-Complex.I / 2) • (X*L-L*X))) :
    z • (W*L-L*W) + (-Complex.I / 2) • (X*(W*L-L*W) - (W*L-L*W)*X) = 0 := by
  have he : W*(X*L) = X*(W*L) := by rw [← mul_assoc,hx.eq,mul_assoc]
  have ht := sub_eq_zero.mpr h.eq
  simp only [mul_add,add_mul,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,
    mul_assoc,he,hx.eq] at ht ⊢
  linear_combination (norm := module) ht

theorem pair_rigidity [Nonempty α] [Nonempty β]
    (hz : z.re ≠ 0)
    (hs : ∀ a, Commute W (siteL A a + siteR B a))
    (hy : ∀ a, Commute W (z • siteL A a + bilinear A B a)) :
    ∃ c : ℂ, W = c • 1 := by
  have hc : CasimirShift A B (pairX A B) := ⟨0,by simp⟩
  have hx := commute_coupling hs
  have hh : (pairX A B)ᴴ = pairX A B := by
    simp only [pairX,conjTranspose_sum,conjTranspose_kronecker,A.herm,B.herm]
  have hl (a : Fin N) : Commute W (siteL A a : PairM α β) := by
    have h := hy a
    rw [bilinear,hc.orientation] at h
    exact sub_eq_zero.mp (pair_gap hh hz (reduce_order hx h))
  refine pair_commutant A B W (fun a => (hl a).eq) fun a => ?_
  have h := ((hs a).sub_right (hl a)).eq
  rwa [add_sub_cancel_left] at h

private lemma left_division {V X Y : PairM α β} (hi : V*U = 1) (hj : U*V = 1)
    (hu : U*X = Y*U) (hw : W*X = Y*W) : Commute (V*W) X := by
  have he : V*Y = X*V := by
    calc
      _ = V * (Y*U) * V := by rw [mul_assoc,mul_assoc,hj,mul_one]
      _ = X*V := by rw [← hu,← mul_assoc,hi,one_mul]
  exact show V*W*X = X*(V*W) by rw [mul_assoc,hw,← mul_assoc,he,mul_assoc]

theorem Intertwines.unique [Nonempty α] [Nonempty β]
    (hu : Intertwines A B z U) (hw : Intertwines A B z W)
    (hz : z.re ≠ 0) (hinv : IsUnit U) :
    ∃ c : ℂ, W = c • U := by
  obtain ⟨u,rfl⟩ := hinv
  have hs (a : Fin N) := left_division u.inv_val u.val_inv (hu.1 a).eq (hw.1 a).eq
  have hy (a : Fin N) := left_division u.inv_val u.val_inv (hu.2 a) (hw.2 a)
  obtain ⟨c,hc⟩ := pair_rigidity hz hs hy
  use c
  simpa only [← mul_assoc,u.val_inv,one_mul,mul_smul_comm,mul_one] using
    congrArg (fun T => u.val * T) hc

end Kpz.ThermalRegister
