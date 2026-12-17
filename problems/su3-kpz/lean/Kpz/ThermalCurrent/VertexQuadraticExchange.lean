import Kpz.ThermalCurrent.VertexQuadraticGate

/-!
# Intertwining the quadratic gate

The defect of the local exchange relation is a constant, because W
anticommutes with Y and the raising and lowering terms form a Lie
vector. It preserves each eigenspace of the auxiliary Casimir, whereas
unitarity forces it to change the sign of W.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

namespace Quadratic

variable (P : Quadratic V α s h)


def C := (c s h:ℂ) • (1 : PairM α (Fin d)) - (1/2:ℂ) • P.W^2

def D (a : Fin N) := adM P.W (P.T a ⊗ₖ 1)

def defect (a : Fin N) :=
  -Complex.I • (adM P.Y (P.J a ⊗ₖ 1) + (1/2:ℂ) • (P.C * P.D a + P.D a * P.C))

lemma shifted_ad (Z : Mat α) :
    adM P.W (Z ⊗ₖ 1) = ∑ b, adM (P.T b) Z ⊗ₖ V.T b := by
  simp only [ad_apply,W,shift,coupling,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,Finset.sum_mul,Finset.mul_sum,sub_kron,
    ← mul_kronecker_mul,Finset.sum_sub_distrib]
  module

lemma WJ (a : Fin N) : adM P.W (P.J a ⊗ₖ 1) = adM P.Y (P.T a ⊗ₖ 1) := by
  rw [P.shifted_ad]
  conv_rhs =>
    simp only [ad_apply,Y,coupling,sum_mul,mul_sum,← sum_sub_distrib,← mul_kronecker_mul,
      one_mul,mul_one]
  refine sum_congr rfl fun b _ => ?_
  rw [← sub_kron,← neg_sub,← ad_apply,P.vector,P.vector]
  simp [G.f_anti a b]

lemma twist_eq (a : Fin N) :
    twist G (fun b => P.T b ⊗ₖ 1) (siteR V) a = (-Complex.I/2 : ℂ) • P.D a := by
  rw [D,P.shifted_ad]
  simp only [twist,siteR,← mul_kronecker_mul,one_mul,mul_one,P.bracket,
    smul_kronecker,sum_kron,Finset.smul_sum]
  refine sum_congr rfl fun b _ => sum_congr rfl fun e _ => ?_
  rw [smul_smul,smul_smul,G.f_anti b a,Complex.ofReal_neg]
  congr 1
  linear_combination (G.f b a e:ℂ)/2 * Complex.I_mul_I

private lemma W_sq (a : Fin N) :
    adM (P.W^2) (P.J a ⊗ₖ 1) = -(P.Y * P.D a + P.D a * P.Y) := by
  have hw := P.WJ a
  have hy : P.W * P.Y + P.Y * P.W = 0 := P.anti
  simp only [D,ad_apply,sq] at hw ⊢
  have h1 := congrArg (P.W * ·) hw
  have h2 := congrArg (· * P.W) hw
  have h3 := congrArg (· * (P.T a ⊗ₖ (1 : Mat (Fin d)))) hy
  have h4 := congrArg ((P.T a ⊗ₖ (1 : Mat (Fin d))) * ·) hy
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_assoc,Matrix.zero_mul,Matrix.mul_zero] at h1 h2 h3 h4 ⊢
  linear_combination (norm := module) h1 + h2 + h3 - h4

private lemma polynomial (W Y T J : Mat α)
    (hv : adM W J = adM Y T)
    (hsq : adM (W^2) J = -(Y * adM W T + adM W T * Y)) (c u : ℂ) :
    let L := ((u^2 + c) • (1:Mat α) - (1/2:ℂ) • W^2) + Complex.I • (u • W - Y)
    let D := adM W T
    let C := c • (1:Mat α) - (1/2:ℂ) • W^2
    L * (u • T + J + (-Complex.I/2:ℂ) • D) - (u • T + J - (-Complex.I/2:ℂ) • D) * L =
      -Complex.I • (adM Y J + (1/2:ℂ) • (C * D + D * C)) := by
  dsimp only
  have hd : W * adM W T + adM W T * W = adM (W^2) T := by
    simp only [ad_apply,sq]
    noncomm_ring
  have hu : Complex.I^2 • (u • (W * adM W T + adM W T * W) -
      (Y * adM W T + adM W T * Y)) = -(u • (W * adM W T + adM W T * W) -
      (Y * adM W T + adM W T * Y)) := by rw [Complex.I_sq,neg_one_smul]
  simp only [ad_apply,Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one] at hv hsq hd hu ⊢
  linear_combination (norm := module)
    (u * Complex.I) • hv - (1/2:ℂ) • hsq + (u/2) • hd - (1/2:ℂ) • hu


lemma identity (u : ℝ) (a : Fin N) :
    P.L u * ((u:ℂ) • (P.T a ⊗ₖ 1) + P.J a ⊗ₖ 1 + (-Complex.I/2:ℂ) • P.D a) -
      ((u:ℂ) • (P.T a ⊗ₖ 1) + P.J a ⊗ₖ 1 - (-Complex.I/2:ℂ) • P.D a) * P.L u =
        P.defect a := polynomial _ _ _ _ (P.WJ a) (P.W_sq a) _ _

lemma K_mul {Z : Mat α} (hz : Commute P.K Z) (A : Mat (Fin d)) :
    Commute (P.K ⊗ₖ 1) (Z ⊗ₖ A) := by
  show _ * _ = _ * _
  rw [← mul_kronecker_mul,← mul_kronecker_mul,hz.eq,one_mul,mul_one]

lemma K_W : Commute (P.K ⊗ₖ 1) P.W :=
  (Commute.sum_right _ _ _ fun i _ => P.K_mul (P.preserve i) _).add_right
    ((Commute.one_right _).smul_right _)

lemma K_defect (a : Fin N) : Commute (P.K ⊗ₖ 1) (P.defect a) := by
  have hY : adM P.Y (P.J a ⊗ₖ 1) = ∑ b, adM (P.J b) (P.J a) ⊗ₖ V.T b := by
    simp only [Y,ad_apply,coupling,Finset.sum_mul,Finset.mul_sum,sub_kron,
      ← mul_kronecker_mul,Finset.sum_sub_distrib,one_mul,mul_one]
  have hD : Commute (P.K ⊗ₖ 1) (P.D a) := by
    have ht := P.K_mul (P.preserve a) 1
    exact (P.K_W.mul_right ht).sub_right (ht.mul_right P.K_W)
  have hC : Commute (P.K ⊗ₖ 1) P.C :=
    ((Commute.one_right _).smul_right _).sub_right ((P.K_W.pow_right 2).smul_right _)
  rw [defect,hY]
  exact ((Commute.sum_right _ _ _ fun b _ => P.K_mul (P.diagonal b a) _).add_right
    (((hC.mul_right hD).add_right (hD.mul_right hC)).smul_right _)).smul_right _

lemma hermD (a : Fin N) : (P.D a)ᴴ = -P.D a := by
  simp [D,ad_apply,conjTranspose_kronecker,P.hermT,P.hermW]

lemma hermC : P.Cᴴ = P.C := by
  simp [C,P.hermW,conjTranspose_pow]

lemma herm_defect (a : Fin N) : (P.defect a)ᴴ = P.defect a := by
  simp [defect,ad_apply,P.hermD,P.hermC,P.hermJ,P.hermY,conjTranspose_kronecker]
  module

private lemma defect_symm {L X Y H : Mat α} {u : ℂ}
    (hl : Lᴴ * L = u • 1) (hx : Xᴴ = X) (hy : Yᴴ = Y) (he : L * X - Y * L = H) :
    Lᴴ * H = Hᴴ * L := by
  rw [← he,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,hx,hy,
    Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc,hl,Matrix.mul_assoc X,
    hl,Matrix.mul_smul,Matrix.smul_mul,one_mul,mul_one,Matrix.mul_assoc]

lemma defect_fix (u : ℝ) (a : Fin N) :
    (P.L u)ᴴ * P.defect a = P.defect a * P.L u := by
  have h := defect_symm (P.L_left u) (he:=P.identity u a)
    (by simp [P.hermJ,P.hermT,conjTranspose_kronecker,P.hermD,neg_div])
    (by simp [P.hermJ,P.hermT,conjTranspose_kronecker,P.hermD,neg_div])
  rwa [P.herm_defect] at h

theorem defect_zero (a : Fin N) : P.defect a = 0 := by
  refine P.no_pair _ (P.K_defect a) ?_
  have hp := P.defect_fix 1 a
  have hm := P.defect_fix (-1) a
  have he := congrArg₂ (fun X Y => X - Y) hp hm
  change (P.L 1)ᴴ * P.defect a - (P.L (-1))ᴴ * P.defect a =
    P.defect a * P.L 1 - P.defect a * P.L (-1) at he
  rw [← Matrix.sub_mul,← conjTranspose_sub,← Matrix.mul_sub] at he
  have hs : P.L 1 - P.L (-1) = (2*Complex.I) • P.W := by
    simp only [L,Complex.ofReal_one,Complex.ofReal_neg,neg_sq]
    module
  rw [hs,conjTranspose_smul,P.hermW,Matrix.smul_mul,Matrix.mul_smul,Complex.star_def,
    map_mul,map_ofNat,Complex.conj_I,mul_neg,neg_smul] at he
  apply (smul_eq_zero.mp (show (2*Complex.I) • (P.W * P.defect a + P.defect a * P.W) = 0 by
    rw [smul_add,← he,add_neg_cancel])).resolve_left (by simp)

/-- The constant coefficient gives a cubic expression in T for the
commutator of two J's, after extracting a physical spin. -/
theorem cubic (a : Fin N) : adM P.Y (P.J a ⊗ₖ 1) =
    -(1/2:ℂ) • (P.C * P.D a + P.D a * P.C) := by
  have h := P.defect_zero a
  unfold defect at h
  have e := (smul_eq_zero.mp h).resolve_left (by simp)
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_left e

theorem intertwine (u : ℝ) (a : Fin N) :
    P.L u * ((u:ℂ) • (P.T a ⊗ₖ 1) + P.J a ⊗ₖ 1 + (-Complex.I/2:ℂ) • P.D a) =
      ((u:ℂ) • (P.T a ⊗ₖ 1) + P.J a ⊗ₖ 1 - (-Complex.I/2:ℂ) • P.D a) * P.L u :=
  sub_eq_zero.mp ((P.identity u a).trans (P.defect_zero a))

theorem exchange (u v : ℝ) (a : Fin N) :
    (P.gate (u-v)).R * ((u : ℂ) • (P.T a ⊗ₖ 1) + (v : ℂ) • siteR V a + P.J a ⊗ₖ 1 +
      twist G (fun b => P.T b ⊗ₖ 1) (siteR V) a) =
    ((u : ℂ) • (P.T a ⊗ₖ 1) + (v : ℂ) • siteR V a + P.J a ⊗ₖ 1 -
      twist G (fun b => P.T b ⊗ₖ 1) (siteR V) a) * (P.gate (u-v)).R := by
  rw [P.twist_eq]
  change (_ • P.L (u-v)) * _ = _ * (_ • P.L (u-v))
  rw [Matrix.smul_mul,Matrix.mul_smul]
  apply congrArg
  have hc := (P.L_total (u-v) a).eq
  have hi := P.intertwine (u-v) a
  simp only [Complex.ofReal_sub,Matrix.mul_add,Matrix.add_mul,Matrix.sub_mul,
    Matrix.mul_smul,Matrix.smul_mul] at hc hi ⊢
  linear_combination (norm := module) (v:ℂ) • hc + hi

end Quadratic
end Kpz.ThermalCurrent
