import Kpz.ThermalCurrent.VertexPowerCasimir
import Kpz.Yangian.WeightSelection
import Kpz.LaxFamily.ChargeConj

/-!
# Transport of the split Casimir to a pair

The same Lie algebra elements act on both factors. Extend the
joint action linearly from the first factor's Lie image to all
matrices, and contract the two copies of that extension against
the split Casimir. The result is the quadratic Casimir of the
joint action, without any choice of basis on the second factor.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

namespace PowerPair

variable {I J : Type} [Fintype I] [Fintype J] {K : ℕ}
    {R : RootBasis V I J} {x : Matrix (Fin d) Unit ℂ} {ν : I → ℝ}

open PairSpectrum

variable {B : Rep G α} {F : Type} [Fintype F] {wt : F → I → ℝ}
    {P : PairSpectrum V B F} {H : I → Mat α} {E : J → Mat α} {ρ : I → ℝ}

variable {D : Type} [Fintype D] [DecidableEq D]

private def liftPair (L : One d →ₗ[ℂ] Mat D) : Two d →ₗ[ℂ] Mat D where
  toFun M := ∑ i, ∑ j, ∑ k, ∑ l, M (i,k) (j,l) •
    (L (Matrix.single i j 1) * L (Matrix.single k l 1))
  map_add' M N := by simp only [Matrix.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' z M := by simp only [Matrix.smul_apply,smul_eq_mul,smul_smul,
    Finset.smul_sum,RingHom.id_apply]

omit [Fintype D] [DecidableEq D] in
private lemma expand (L : One d →ₗ[ℂ] Mat D) (M : One d) :
    L M = ∑ i, ∑ j, M i j • L (Matrix.single i j 1) := by
  have he : M = ∑ i, ∑ j, M i j • Matrix.single i j 1 := by
    simp only [Matrix.smul_single,smul_eq_mul,mul_one]
    exact Matrix.matrix_eq_sum_single M
  conv_lhs => rw [he]
  simp only [map_sum,map_smul]

private lemma liftPair_kron (L : One d →ₗ[ℂ] Mat D) (M N : One d) :
    liftPair L (M ⊗ₖ N) = L M * L N := by
  rw [expand L M,expand L N]
  simp only [liftPair,LinearMap.coe_mk,AddHom.coe_mk,kronecker_apply,
    Finset.sum_mul]
  simp only [Finset.mul_sum,smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm]

lemma split (R : RootBasis V I J) (L : One d →ₗ[ℂ] Mat D) :
    (∑ b, L (V.T b) * L (V.T b)) = (∑ a, L (R.H a) * L (R.H a)) +
      ∑ i, (L (R.E i) * L (R.F i) + L (R.F i) * L (R.E i)) := by
  have he := congrArg (liftPair L) R.dual_basis
  simp only [coupling,map_sum,map_add,liftPair_kron] at he
  exact he


private def diagonal (V : Rep G (Fin d)) (B : Rep G α) :
    (Fin N → ℂ) →ₗ[ℂ] PairM (Fin d) α where
  toFun z := joint (V.lc z) (B.lc z)
  map_add' z w := by
    rw [map_add,map_add,joint,joint,joint,add_kronecker,kronecker_add]
    abel
  map_smul' c z := by
    rw [map_smul,map_smul,joint,joint,smul_kronecker,kronecker_smul,smul_add]
    rfl

private lemma diagonal_ad (M M' : One d) (Y Y' : Mat α) :
    adM (joint M Y) (joint M' Y') = joint (adM M M') (adM Y Y') := by
  simp only [joint,ad_apply,add_mul,mul_add,← mul_kronecker_mul,mul_one,one_mul,
    sub_kron,kron_sub]
  abel

private def bracket (G : LieAlg N) (z w : Fin N → ℂ) : Fin N → ℂ :=
  ∑ b, z b • (fun g => Complex.I * ∑ e, w e * G.f b e g)

private lemma lc_bracket (B : Rep G α) (z w : Fin N → ℂ) :
    adM (B.lc z) (B.lc w) = B.lc (bracket G z w) := by
  rw [B.lc_apply z,ad_apply,bracket,map_sum,Finset.sum_mul,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [smul_mul_assoc,mul_smul_comm,← smul_sub,B.comm_lc,map_smul]

theorem action (V : Rep G (Fin d)) (B : Rep G α) (hV : V.cT ≠ 0) :
    ∃ L : One d →ₗ[ℂ] PairM (Fin d) α,
      (∀ z, L (V.lc z) = joint (V.lc z) (B.lc z)) ∧
      (∀ b, L (V.T b) = joint (V.T b) (B.T b)) ∧
      ∀ M ∈ lieImage V, ∀ M' ∈ lieImage V, L (adM M M') = adM (L M) (L M') := by
  obtain ⟨U,hU⟩ := V.lc.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (V.lc_injective hV))
  let L := (diagonal V B).comp U
  have h (z : Fin N → ℂ) : L (V.lc z) = joint (V.lc z) (B.lc z) := by
    rw [show L = (diagonal V B).comp U from rfl,LinearMap.comp_apply,
      ← LinearMap.comp_apply U,hU,LinearMap.id_apply]
    rfl
  refine ⟨L,h,?_,?_⟩
  · intro b
    simpa only [Rep.lc_single,one_smul] using h (fun e => if b = e then 1 else 0)
  rintro _ ⟨z,rfl⟩ _ ⟨w,rfl⟩
  rw [h,h,diagonal_ad,lc_bracket,lc_bracket,h]


variable [NeZero d] [Nonempty α]

lemma joint_squared (V : Rep G (Fin d)) (B : Rep G α) :
    (∑ b, joint (V.T b) (B.T b) * joint (V.T b) (B.T b)) =
      (((N:ℝ)*V.cT + N*B.cT:ℝ):ℂ) • 1 + (2:ℂ) • pairX V B := by
  simp only [joint,add_mul,mul_add,← mul_kronecker_mul,one_mul,mul_one,
    Finset.sum_add_distrib,← sum_kron,← kron_sum,generator_casimir,
    smul_kronecker,kronecker_smul,one_kronecker_one,pairX,two_smul,
    Complex.ofReal_add,add_smul]
  abel

lemma joint_eigen (P : PairSpectrum V B F) (j : F) {X : PairM (Fin d) α}
    (hx : P.P j * X = X) :
    (∑ b, joint (V.T b) (B.T b) * joint (V.T b) (B.T b)) * X =
      (((N:ℝ)*V.cT + N*B.cT + 2*P.x j:ℝ):ℂ) • X := by
  have he : pairX V B * X = (P.x j:ℂ) • X := by
    conv_lhs => rw [← hx]
    rw [← mul_assoc,P.eig,smul_mul_assoc,hx]
  rw [joint_squared,add_mul,smul_mul_assoc,one_mul,smul_mul_assoc,he,smul_smul,
    ← add_smul]
  simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat]

end PowerPair
end Kpz.ThermalCurrent
