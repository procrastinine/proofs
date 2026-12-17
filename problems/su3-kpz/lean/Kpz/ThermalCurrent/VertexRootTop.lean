import Kpz.ThermalCurrent.VertexRootDual

/-!
# Selecting the highest sector

The tensor product of highest columns is a nonzero highest vector.
At least one irreducible summand has nonzero projection onto that
vector, and each such summand has the sum of the two weights.
This fixes the root used to normalize the rational labels.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent


namespace Reduction

open scoped ComplexOrder


open PairSpectrum

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {α : Type} [Fintype α] [DecidableEq α] {B : Rep G α}
    {I J F : Type} [Fintype I] [Fintype J] [Fintype F] {R : RootBasis V I J}
    {H : I → Mat α} {E : J → Mat α} {P : PairSpectrum V B F}

variable {n : ℕ} {W : Rep G (Fin n)} {U : RootBasis W I J}
    {Q : PairSpectrum V W F} {wt : F → I → ℝ}
    {x : Matrix (Fin d) Unit ℂ} {y : Matrix (Fin n) Unit ℂ}
    {ν μ : I → ℝ}

private lemma tensor_nonzero {X : One d} {Y : One n} (hx : X ≠ 0) (hy : Y ≠ 0) :
    X ⊗ₖ Y ≠ 0 := by
  obtain ⟨i,j,hij⟩ : ∃ i j, X i j ≠ 0 := by
    by_contra! h
    exact hx (Matrix.ext h)
  obtain ⟨k,l,hkl⟩ : ∃ k l, Y k l ≠ 0 := by
    by_contra! h
    exact hy (Matrix.ext h)
  intro he
  have hv := congrArg (fun A => A (i,k) (j,l)) he
  exact mul_ne_zero hij hkl hv

theorem highest_tensor (hx : R.HighestColumn ν x) (hy : U.HighestColumn μ y) :
    ∃ X : PairM (Fin d) (Fin n), X ≠ 0 ∧
      (∀ j, joint (R.E j) (U.E j) * X = 0) ∧
      ∀ a, joint (R.H a) (U.H a) * X = ((ν + μ) a:ℂ) • X := by
  refine ⟨(x*xᴴ) ⊗ₖ (y*yᴴ),tensor_nonzero
    (fun h => hx.nonzero (Matrix.self_mul_conjTranspose_eq_zero.mp h))
    (fun h => hy.nonzero (Matrix.self_mul_conjTranspose_eq_zero.mp h)),?_,?_⟩
  · intro j
    rw [joint,add_mul,← mul_kronecker_mul,← mul_kronecker_mul,
      ← Matrix.mul_assoc (R.E j),← Matrix.mul_assoc (U.E j),hx.raised,hy.raised,
      Matrix.zero_mul,Matrix.zero_mul,zero_kronecker,kronecker_zero,zero_add]
  intro a
  rw [joint,add_mul,← mul_kronecker_mul,← mul_kronecker_mul,one_mul,one_mul,
    ← Matrix.mul_assoc (R.H a),← Matrix.mul_assoc (U.H a),hx.cartan,hy.cartan,
    Matrix.smul_mul,Matrix.smul_mul,smul_kronecker,kronecker_smul,
    Pi.add_apply,Complex.ofReal_add,add_smul]

theorem highest_sector (D : Q.HighestSectors R U.H U.E wt)
    (hx : R.HighestColumn ν x) (hy : U.HighestColumn μ y) :
    ∃ j, wt j = ν + μ := by
  obtain ⟨X,hn,he,hw⟩ := highest_tensor hx hy
  obtain ⟨j,hj⟩ : ∃ j, Q.P j * X ≠ 0 := by
    by_contra! hh
    have ha := congrArg (· * X) Q.complete
    simp only [Finset.sum_mul,hh,sum_const_zero,one_mul] at ha
    exact hn ha.symm
  have hp (i : J) : joint (R.E i) (U.E i) * (Q.P j * X) = 0 := by
    rw [← mul_assoc,← (Q.joint_inv j (D.positive i)).eq,mul_assoc,he,mul_zero]
  refine ⟨j,?_⟩
  ext a
  have hf := D.weight j (Q.P j * X) (by rw [← mul_assoc,Q.idem]) hp a
  rw [← mul_assoc,← (Q.joint_inv j (D.cartan a)).eq,mul_assoc,hw,mul_smul_comm] at hf
  exact Complex.ofReal_injective (smul_left_injective ℂ hj hf.symm)

theorem Matching.physical [NeZero d] [NeZero n] [Nonempty J] {ρ : I → ℝ}
    (m : Matching R W U.H U.E) (h : RootFrame R ρ)
    (hx : R.HighestColumn ν x) (hy : U.HighestColumn μ y) :
    ∃ (F : Type) (_ : Fintype F) (Q : PairSpectrum V W F) (root : F) (wt : F → I → ℝ),
      Q.HighestSectors R U.H U.E wt ∧ wt root = ν + μ := by
  obtain ⟨F,inst,Q,wt,D⟩ := m.product h
  obtain ⟨root,ht⟩ := highest_sector D hx hy
  exact ⟨F,inst,Q,root,wt,D,ht⟩

end Reduction
end Kpz.ThermalCurrent
