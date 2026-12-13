module

public import Kpz.Profile.WaveSquareOrder
public import Kpz.Profile.WaveSquareIdeal

/-!
# Dissipation of the tangent error

The two flows can be subtracted in the original coordinates. Only a
pointwise change of basis is needed to estimate the linear term in the
difference. Thus no derivative of the basis in Hilbert--Schmidt norm is
required.
-/

@[expose] public section

noncomputable section

open Set
open scoped RealInnerProductSpace

namespace Kpz.Profile.UniformColour.Certificate.Square

open Schur

variable {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Basis

variable (e : Basis G H) (I : HilbertIdeal E (Op H)) {t F : ℝ}
  {X Y V R : E}

private lemma linear (ht : 0 ≤ t) {U : Op G} (hy : I.op Y = e.operator ht (off U)) :
    ⟪Y,I.ad (e.K t) (I.skew e.Z Y)⟫ ≤ 0 := by
  let φ := e.operator ht
  let T := φ (Schur.diagonal (e.a.U t) (star (e.a.U t)))
  let R := φ (Schur.diagonal (e.a.B t) (e.a.C t))
  let S := φ (Schur.diagonal (e.a.C t-e.a.B t) (e.a.C t-e.a.B t))
  have he : I.ad (e.K t) (I.skew e.Z Y) =
      I.left (e.K t) (I.sandwich T T Y - I.sandwich (star T) (star T) Y) -
        I.sandwich R S Y - I.sandwich S R Y := by
    apply I.faithful
    rw [I.op_ad,I.op_skew,map_sub,map_sub,I.op_left,map_sub,I.op_sandwich,I.op_sandwich,
      I.op_sandwich,I.op_sandwich,hy,e.representation ht,← e.represented_shift ht]
    exact mapped_block φ (U:=e.a.U t) (e.a.selfB t ht) (e.a.selfC t ht) U
  have hc : e.K t * T = T * e.K t := by
    rw [e.representation ht]
    exact (map_mul φ _ _).symm.trans ((congrArg φ (sign_commutes _)).trans (map_mul φ _ _))
  obtain ⟨hr,hs⟩ := e.positive ht
  rw [he,inner_sub_right,inner_sub_right,I.skew_sandwich T (e.K t) Y (e.self ht) hc]
  exact sub_nonpos.mpr ((sub_nonpos.mpr (I.sandwich_positive R S Y hr hs)).trans
    (I.sandwich_positive S R Y hs hr))

private lemma tangent (ht : 0 ≤ t) (hx : I.op X * e.J = -(e.J * I.op X)) :
    ⟪X,I.ad (e.K t) (I.skew e.Z (X-I.normal (e.K t) X))⟫ ≤ 0 := by
  obtain ⟨D,U,hd⟩ := e.extract ht hx
  let Y := X-I.normal (e.K t) X
  have hy : I.op Y = e.operator ht (off U) := by
    rw [show I.op Y = I.op X - I.op (I.normal (e.K t) X) from map_sub _ _ _,
      I.op_normal,e.representation ht,hd]
    simpa only [map_sub,map_add,map_mul,map_smul] using
      congrArg (e.operator ht) (split_error D U)
  have hh := e.linear I ht hy
  unfold Y at hh
  rw [inner_sub_left,I.normal_orthogonal (e.K t) X _ (e.square ht) (e.self ht),sub_zero] at hh
  exact hh

private lemma normal_error (ht : 0 ≤ t)
    (hd : ∃ D, I.op D = (e.K t + I.op X)*(e.K t + I.op X)-1 ∧ ‖D‖ ≤ F) :
    ⟪X,I.ad (e.K t) (I.skew e.Z (I.normal (e.K t) X))⟫ ≤ ‖X‖ * (F+‖X‖^2) := by
  have hz := (CStarRing.norm_of_mem_unitary e.unitaryZ).le
  have hz' := (CStarRing.norm_of_mem_unitary (Unitary.star_mem e.unitaryZ)).le
  have h₁ := I.normal_bound (e.K t) X (e.bounded t ht) (e.square ht) hd
  have h₂ := I.skew_norm e.Z (I.normal (e.K t) X) hz hz'
  apply (real_inner_le_norm _ _).trans
  exact mul_le_mul_of_nonneg_left ((I.ad_norm (e.K t) _ (e.bounded t ht)).trans
    ((mul_le_mul_of_nonneg_left h₂ (by norm_num)).trans h₁)) (norm_nonneg _)

/-- Both occurrences of the finite-colour operator in the quadratic evolution
are retained. Its commutator with the error contributes zero to the energy. -/
theorem growth (ht : 0 ≤ t)
    (hx : I.op X * e.J = -(e.J * I.op X)) (hs : IsSelfAdjoint (e.K t + I.op X))
    (hd : ∃ D, I.op D = (e.K t + I.op X)*(e.K t + I.op X)-1 ∧ ‖D‖ ≤ F)
    (hv : I.op V = flow e.Z (e.K t + I.op X) - flow e.Z (e.K t) + I.op R)
    (hr : ‖R‖ ≤ 3*F) : ⟪X,V⟫ ≤ ‖X‖ * (‖X‖^2+4*F) := by
  let D := I.normal (e.K t) X
  let A := Square.rotation e.Z (e.K t + I.op X)
  have he : V = -I.ad A X + I.ad (e.K t) (I.skew e.Z (X-D)) +
      I.ad (e.K t) (I.skew e.Z D) + R := by
    apply I.faithful
    have hb : Square.rotation e.Z (I.op X - I.op D) =
        Square.rotation e.Z (I.op X) - Square.rotation e.Z (I.op D) := by
      simp only [Square.rotation,mul_sub,sub_mul]
      module
    simp only [hv,map_add,map_neg,map_sub,I.op_ad,I.op_skew,flow_sub,hb]
    unfold bracket A
    noncomm_ring
  have h₁ := e.tangent I ht hx
  have h₂ := e.normal_error I ht hd
  have h₃ := (real_inner_le_norm X R).trans
    (mul_le_mul_of_nonneg_left hr (norm_nonneg X))
  rw [he,inner_add_right,inner_add_right,inner_add_right,inner_neg_right,
    I.ad_skew A X (rotation_skew _ hs)]
  unfold D
  linarith only [h₁,h₂,h₃]

end Basis

end Kpz.Profile.UniformColour.Certificate.Square
