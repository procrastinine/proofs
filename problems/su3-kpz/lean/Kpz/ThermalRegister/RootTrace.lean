import Kpz.ThermalRegister.RisingTrace
import Kpz.Yangian.MatchedColumns
import Kpz.ThermalCurrent.VertexRayRadius

/-!
# Vanishing of the symmetric cubic trace on a root line

If the highest weight is a root, its reflection supplies the opposite
weight, necessarily a lowest weight by the radius bound. The site is
therefore equivalent to its contragredient. This argument needs no
special choices of matrices in either exceptional family.
-/

noncomputable section
open scoped ComplexOrder
open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.ThermalVertex

namespace Kpz.ThermalCurrent.Quadratic.SpinSkew

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {I J : Type} [Fintype I] [Fintype J] {R : RootBasis V I J}
    {x y : Matrix (Fin d) Unit ℂ} {ν ρ : I → ℝ}

def negateTranspose (d : ℕ) : Module.End ℂ (One d) where
  toFun A := -Aᵀ
  map_add' A B := by rw [transpose_add,neg_add]
  map_smul' z A := by rw [transpose_smul,smul_neg]; rfl

lemma dual_column (hy : y ≠ 0) (hc : ∀ a, R.H a * y = -(ν a:ℂ) • y)
    (hf : ∀ j, R.F j * y = 0) : R.Match ν (negateTranspose d) yᴴᵀ := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro A B
    change -(adM A B)ᵀ = adM (-Aᵀ) (-Bᵀ)
    rw [ad_apply,ad_apply,transpose_sub,transpose_mul,transpose_mul,neg_sub,neg_mul_neg,
      neg_mul_neg]
  · intro A
    change -Aᴴᵀ = (-Aᵀ)ᴴ
    rw [conjTranspose_neg]
    rfl
  · intro he
    exact hy (by simpa using congrArg (fun M => Mᵀᴴ) he)
  · intro j
    change -(R.E j)ᵀ * yᴴᵀ = 0
    rw [Matrix.neg_mul,← transpose_mul]
    have he := congrArg conjTranspose (hf j)
    rw [RootBrackets.F,conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_zero] at he
    rw [he,transpose_zero,neg_zero]
  intro a
  change -(R.H a)ᵀ * yᴴᵀ = _
  have he := congrArg conjTranspose (hc a)
  rw [conjTranspose_mul,R.herm,conjTranspose_smul,star_neg,
    Complex.star_def,Complex.conj_ofReal] at he
  rw [Matrix.neg_mul,← transpose_mul,he,transpose_smul,neg_smul,neg_neg]

lemma of_columns (hv : V.cT ≠ 0) (hx : R.HighestColumn ν x) (hy : y ≠ 0)
    (hc : ∀ a, R.H a * y = -(ν a:ℂ) • y) (hf : ∀ j, R.F j * y = 0) : SpinSkew V := by
  obtain ⟨W,Z,hz,hw,he⟩ := hx.equivalent (dual_column hy hc hf) hv
  have hd (a : Fin N) : V.T a = Z * (-(V.T a)ᵀ) * W := (he a).symm
  intro a b c
  calc
    _ = ntr ((Z * (-(V.T a)ᵀ) * W) *
        ((Z * (-(V.T b)ᵀ) * W) * (Z * (-(V.T c)ᵀ) * W))) := by
          rw [← hd,← hd,← hd]
    _ = _ := by
      have hm (X Y : One d) : (Z * X * W) * (Z * Y * W) = Z * (X * Y) * W := by
        simp only [mul_assoc,← mul_assoc W Z,hw,one_mul]
      rw [hm,hm,ntr_mul_comm _ W,← mul_assoc,← mul_assoc,hw,one_mul,
        neg_mul_neg,Matrix.neg_mul,← transpose_mul,← transpose_mul,
        ntr,ntr,trace_neg,trace_transpose,mul_neg,Matrix.trace_mul_comm]

lemma of_opposite [Nonempty J] (H : RootFrame R ρ) (hx : R.HighestColumn ν x)
    (ho : StringWeight.Occurs R (-ν)) : SpinSkew V := by
  obtain ⟨Y,hw,hn⟩ := ho
  have hx' : R.HasWeight (x*xᴴ) ν := fun a => by
    rw [← Matrix.mul_assoc,hx.cartan,Matrix.smul_mul]
  have hn' : x*xᴴ ≠ 0 := fun e => hx.nonzero (Matrix.self_mul_conjTranspose_eq_zero.mp e)
  have hf (j : J) : R.F j * Y = 0 := by
    by_contra he
    have hh := StringWeight.radius H hx (hw.lower j) he
    rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,neg_dotProduct,dotProduct_neg,
      neg_neg,neg_dotProduct,dotProduct_neg,dotProduct_comm ν (R.rootWeight j)] at hh
    have hc := (StringWeight.dominant H hx' hn' (i:=j)
      (by rw [← Matrix.mul_assoc,hx.raised,Matrix.zero_mul])).1
    linarith [Branching.square_positive R j]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hi
  let e := Matrix.single j () (1:ℂ)
  refine of_columns H.positive.ne' hx (y:=Y*e) ?_ ?_ ?_
  · intro he
    apply hj
    simpa [e,Matrix.mul_apply,Matrix.single_apply] using congrArg (fun X => X i ()) he
  · intro a
    rw [← Matrix.mul_assoc,hw a,Matrix.smul_mul,Pi.neg_apply,Complex.ofReal_neg]
  · intro k
    rw [← Matrix.mul_assoc,hf k,Matrix.zero_mul]

theorem of_root {j : J} (H : RootFrame R ρ) (hx : R.HighestColumn (R.rootWeight j) x) :
    SpinSkew V := by
  have : Nonempty J := ⟨j⟩
  have hw : R.HasWeight (x*xᴴ) (R.rootWeight j) := fun a => by
    rw [← Matrix.mul_assoc,hx.cartan,Matrix.smul_mul]
  have hn : x*xᴴ ≠ 0 := fun e => hx.nonzero (Matrix.self_mul_conjTranspose_eq_zero.mp e)
  obtain ⟨k,hk,Y,hy,hY⟩ := StringWeight.reflect H j hw hn
  have he := mul_right_cancel₀ (Branching.square_positive R j).ne' hk
  rw [← he,two_smul,sub_add_eq_sub_sub,sub_self,zero_sub] at hY
  exact of_opposite H hx ⟨Y,hY,hy⟩

end Kpz.ThermalCurrent.Quadratic.SpinSkew
