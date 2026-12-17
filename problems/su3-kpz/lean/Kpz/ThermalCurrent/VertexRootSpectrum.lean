import Kpz.ThermalCurrent.VertexRootBlocks
import Kpz.ThermalCurrent.VertexPowerTransfer

/-!
# Irreducible pair spectra from finite representations

Decompose the joint spin action first. Every invariant projection
commutes with the pair interaction by the formula for the joint
Casimir. The interaction consequently acts by a real scalar on each
irreducible summand, including when several such scalars coincide.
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

def generators (V : Rep G (Fin d)) (B : Rep G α) (b : Fin N) :=
  joint (V.T b) (B.T b)

theorem generators_herm (V : Rep G (Fin d)) (B : Rep G α) (b : Fin N) :
    (generators V B b)ᴴ = generators V B b := by
  simp only [generators,joint,conjTranspose_add,conjTranspose_kronecker,
    conjTranspose_one,V.herm,B.herm]

lemma block {j : F} (h : P.Irreducible) :
    Block (generators V B) (P.P j) :=
  ⟨P.nonzero _,P.herm _,P.idem _,P.inv _,h _⟩

variable [NeZero d] [Nonempty α]

lemma pair_commutes {Q : PairM (Fin d) α} (hp : ∀ b, Commute Q (generators V B b)) :
    Commute Q (pairX V B) := by
  have hc (b : Fin N) : adM Q (joint (V.T b) (B.T b)) = 0 := sub_eq_zero.mpr (hp b).eq
  have he := congrArg (adM Q) (PowerPair.joint_squared V B)
  simp only [map_sum,ad_mul,hc,zero_mul,mul_zero,add_zero,sum_const_zero,map_add,map_smul,
    show adM Q 1 = 0 by simp [ad_apply],smul_zero,zero_add] at he
  have hh := (smul_eq_zero.mp he.symm).resolve_left (by norm_num)
  exact sub_eq_zero.mp hh

lemma pair_scalar {Q : PairM (Fin d) α} (h : Block (generators V B) Q) :
    ∃ x : ℝ, pairX V B * Q = (x:ℂ) • Q := by
  have hr := pair_commutes h.inv
  have hi (b : Fin N) : Commute (pairX V B) (generators V B b) := by
    apply sub_eq_zero.mp
    change adM (pairX V B) (siteL V b + siteR B b) = 0
    rw [map_add,pair_ad_left,pair_ad_right]
    simp only [neg_mul,neg_smul,Finset.sum_neg_distrib,neg_add_cancel]
  obtain ⟨z,hz⟩ := h.scalar (pairX V B * Q) (by rw [← mul_assoc,hr.eq,mul_assoc,h.idem])
    (by rw [mul_assoc,h.idem]) (fun i => (hi i).mul_left (h.inv i))
  have hh : (pairX V B)ᴴ = pairX V B := by
    simp only [pairX,conjTranspose_sum,conjTranspose_kronecker,V.herm,B.herm]
  have he := congrArg Matrix.conjTranspose hz
  rw [conjTranspose_mul,hh,h.herm,hr.eq,hz,conjTranspose_smul,h.herm,
    Complex.star_def] at he
  have hc := Complex.conj_eq_iff_re.mp (smul_left_injective ℂ h.nonzero he.symm)
  exact ⟨z.re,by rw [hc,hz]⟩

theorem spectrum (V : Rep G (Fin d)) (B : Rep G α) :
    ∃ (J : Type) (_ : Fintype J) (P : PairSpectrum V B J), P.Irreducible := by
  obtain ⟨J,inst,Q,hq,ho,hf⟩ := decompose _ (generators_herm V B)
  choose x hx using fun j => pair_scalar (hq j)
  exact ⟨J,inst,{ P := Q, x := x, complete := hf
                  nonzero := fun j => (hq j).nonzero
                  herm := fun j => (hq j).herm
                  idem := fun j => (hq j).idem
                  orth := ho
                  inv := fun j => (hq j).inv
                  eig := hx }, fun j => (hq j).scalar⟩

end Reduction
end Kpz.ThermalCurrent
