module

public import Kpz.Profile.WaveSquareBlocks
public import Kpz.Profile.WaveSchurPainleve
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# Positivity in the moving basis

The Schur recursion determines the coefficient order. Completeness of
the two families of polynomials then gives operator positivity, so both
diagonal factors in the dissipative term are squares.
-/

@[expose] public section

noncomputable section

open Set Matrix
open scoped InnerProductSpace ComplexOrder ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Square

open Schur

variable {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma basis_positive {A : Op G} (h : IsSelfAdjoint A)
    (v : HilbertBasis ℕ ℂ G) (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hv : ∀ i, A (v i) = a i • v i) : 0 ≤ A := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive,ContinuousLinearMap.isPositive_iff']
  refine ⟨h,?_⟩
  intro x
  rw [← v.tsum_inner_mul_inner (A x) x]
  apply tsum_nonneg
  intro i
  have hi : ⟪A x,v i⟫_ℂ = (a i : ℂ)*⟪x,v i⟫_ℂ := by
    rw [← h.star_eq,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left,
      hv,← Complex.coe_smul,inner_smul_right]
  rw [hi,mul_assoc,← inner_conj_symm (𝕜:=ℂ) (v i) x,Complex.mul_conj',← Complex.ofReal_pow]
  exact mul_nonneg (Complex.zero_le_real.mpr (ha _)) (Complex.zero_le_real.mpr (sq_nonneg _))

private lemma mapped_positive (φ : Blocks (Op G) →⋆ₐ[ℝ] Op H)
    {B C : Op G} (hb : 0 ≤ B) (hc : 0 ≤ C) :
    ∃ R, φ (Schur.diagonal B C) = star R * R := by
  obtain ⟨b,hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hb
  obtain ⟨c,hc⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hc
  exact ⟨φ (Schur.diagonal b c), by rw [hb,hc,← diag_product,map_mul,map_star]⟩

/-- Conditions on the limiting flow on the two copies of the half-line
and the change of basis. The coefficients will be recovered from the
derivative of the basis and the constant shift. -/
structure Basis (G H : Type*) [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  split : Splitting G H
  a : Coordinates G
  W : ℝ → Op H
  K : ℝ → Op H
  Z : Op H
  J : Op H
  dense : ⊤ ≤ (Submodule.span ℂ (Set.range a.v)).topologicalClosure
  first : ∀ t, 0 ≤ t → a.b t 0 = 1
  zero : ∀ i, a.b 0 (i+1) = 0
  unitaryZ : Z ∈ unitary (Op H)
  unitaryW : ∀ t, 0 ≤ t → W t ∈ unitary (Op H)
  shift : ∀ t, 0 ≤ t → star (W t) * Z * W t = split.block (a.matrix t)
  flip : ∀ t, 0 ≤ t → star (W t) * J * W t = split.block (Schur.flip (Op G))
  rotation : ∀ t, 0 ≤ t → StrongDeriv W (W t * split.block (a.generator t)) t
  bounded : ∀ t, 0 ≤ t → ‖K t‖ ≤ 1
  evolution : ∀ t, 0 ≤ t → StrongDeriv K (flow Z (K t)) t
  initial : K 0 = W 0 * split.block (sign (Op G)) * star (W 0)

namespace Basis

variable [Nontrivial H] (e : Basis G H) {t : ℝ}

theorem flow_coefficients : Schur.ScalarFlow e.a.b := by
  refine ⟨e.first,e.zero,?_,fun x hx =>
    e.a.derivative e.split e.unitaryW e.shift e.unitaryZ hx (e.rotation x hx)⟩
  intro x hx i
  cases i with
  | zero => rw [e.first x hx,abs_one]
  | succ i =>
    exact e.a.bound hx (e.a.unitary_matrix e.split e.unitaryW e.shift e.unitaryZ hx) i

theorem ordered (ht : 0 ≤ t) : 0 ≤ e.a.B t ∧ 0 ≤ e.a.C t ∧ e.a.B t ≤ e.a.C t := by
  have h := e.flow_coefficients
  have hp (i : ℕ) : 0 ≤ e.a.b t i := by
    rcases ht.eq_or_lt with rfl|ht'
    · cases i with
      | zero => rw [e.first 0 le_rfl]; norm_num
      | succ i => rw [e.zero]
    exact (h.positive ht' i).le
  have hq (i : ℕ) : e.a.b t (i+1) ≤ e.a.b t i := by
    rcases ht.eq_or_lt with rfl|ht'
    · rw [e.zero]
      exact hp i
    exact (h.decreasing ht' (Nat.lt_succ_self _)).le
  let v := HilbertBasis.mk e.a.ortho e.dense
  have hv : ⇑v = e.a.v := HilbertBasis.coe_mk _ _
  refine ⟨basis_positive (e.a.selfB t ht) v (fun i => e.a.b t (i+1)) (fun i => hp _)
    (by rw [hv]; exact e.a.first t ht),basis_positive (e.a.selfC t ht) v (e.a.b t) hp
      (by rw [hv]; exact e.a.second t ht),?_⟩
  apply sub_nonneg.mp
  apply basis_positive ((e.a.selfC t ht).sub (e.a.selfB t ht)) v
    (fun i => e.a.b t i - e.a.b t (i+1)) (fun i => sub_nonneg.mpr (hq i))
  intro i
  rw [hv,_root_.sub_apply,e.a.first t ht,e.a.second t ht,sub_smul]

omit [Nontrivial H] in
def operator (ht : 0 ≤ t) := transport e.split.block (e.unitaryW t ht)

theorem positive (ht : 0 ≤ t) :
    (∃ R, e.operator ht (Schur.diagonal (e.a.B t) (e.a.C t)) = star R * R) ∧
    (∃ S, e.operator ht (Schur.diagonal (e.a.C t - e.a.B t) (e.a.C t - e.a.B t))
      = star S * S) := by
  obtain ⟨hb,hc,hd⟩ := e.ordered ht
  exact ⟨mapped_positive _ hb hc,mapped_positive _ (sub_nonneg.mpr hd) (sub_nonneg.mpr hd)⟩

theorem representation (ht : 0 ≤ t) : e.K t = e.operator ht (sign (Op G)) :=
  (diagonalization e.split.block e.unitaryW e.shift e.flip e.a.selfB e.a.selfC e.rotation
    e.bounded e.evolution e.initial ht).1

theorem self (ht : 0 ≤ t) : star (e.K t) = e.K t := by
  rw [e.representation ht,← map_star,sign_star]

theorem square (ht : 0 ≤ t) : e.K t * e.K t = 1 := by
  rw [e.representation ht,← map_mul,sign_square,map_one]

omit [Nontrivial H] in
theorem represented_shift (ht : 0 ≤ t) : e.operator ht (e.a.matrix t) = e.Z :=
  transport_eq e.split.block (e.unitaryW t ht) (e.shift t ht)

omit [Nontrivial H] in
theorem represented_flip (ht : 0 ≤ t) : e.operator ht (Schur.flip (Op G)) = e.J :=
  transport_eq e.split.block (e.unitaryW t ht) (e.flip t ht)

omit [Nontrivial H] in
theorem extract (ht : 0 ≤ t) {X : Op H} (hx : X * e.J = -(e.J * X)) :
    ∃ D Y : Op G, X = e.operator ht (error D Y) := by
  let P := star (e.W t) * X * e.W t
  let M : Blocks (Op G) := Matrix.of fun i j =>
    ContinuousLinearMap.adjoint (e.split.axis i) ∘L P ∘L e.split.axis j
  have he : e.split.block M = P := by
    apply e.split.ext_op
    intro i v
    rw [e.split.block_axis]
    exact e.split.reconstruct _
  have hf : e.operator ht M = X :=
    transport_eq e.split.block (e.unitaryW t ht) he.symm
  have hm : M * Schur.flip (Op G) = -(Schur.flip (Op G) * M) := by
    apply e.split.injective
    rw [map_mul,map_neg,map_mul,he,← e.flip t ht]
    unfold P
    simp only [mul_assoc,← mul_assoc (e.W t) (star (e.W t)),
      Unitary.mul_star_self_of_mem (e.unitaryW t ht),one_mul]
    rw [← mul_assoc X e.J,hx,neg_mul,mul_neg,mul_assoc]
  have h₀ := congrArg (fun R : Blocks (Op G) => R 0 0) hm
  have h₁ := congrArg (fun R : Blocks (Op G) => R 0 1) hm
  simp only [Matrix.neg_apply,Matrix.mul_apply,Fin.sum_univ_two] at h₀ h₁
  simp [Schur.flip] at h₀ h₁
  have hM : M = error (M 0 0) (M 0 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [error,h₀,h₁]
  exact ⟨_,_,hf.symm.trans (congrArg (e.operator ht) hM)⟩

end Basis

end Kpz.Profile.UniformColour.Certificate.Square
