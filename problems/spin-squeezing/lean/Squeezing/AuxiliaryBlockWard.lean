module

public import Squeezing.AuxiliaryBlockGibbs

@[expose] public section

/-!
# Fluctuations transverse to a selecting field

A ladder step changes the field energy by a fixed amount, so detailed
balance expresses the transverse variance in terms of the aligned mean.
The finite identity applies to any rotational interaction.
-/

noncomputable section
namespace Squeezing.AuxiliaryBlock

open ChainOperators HybridCasimir HybridGibbs Conjecture Velocity GibbsSymmetry
open Layer.Thermal Filter
open scoped Topology

variable {n N : ℕ} {x y u w r : ℝ} {A B C K T : Op N}

theorem zero_of_bracket (h : Commute T A) (hb : B*A-A*B = Complex.I • C) (β : ℝ) :
    gibbs T C β = 0 := by
  have hz := bracket_zero T A B h β
  dsimp only at hz
  rw [hb,mul_scalar,trace_smul,mul_eq_zero] at hz
  simp only [gibbs,hz.resolve_left Complex.I_ne_zero,zero_div,Complex.zero_re]

theorem step_balance {L R : Op N} {a : ℝ} (h : L*T-T*L = ((-a:ℝ):ℂ) • L) (β : ℝ) :
    gibbs T (R*L) β = Real.exp (β*a)*gibbs T (L*R) β := by
  have he := shifted h (-(β:ℂ))
  rw [Complex.ofReal_neg,neg_mul_neg,←Complex.ofReal_mul,←Complex.ofReal_exp] at he
  let W := expo T (-(β:ℂ))
  change (basisTrace (W * (R*L))/basisTrace W).re =
    Real.exp (β*a)*(basisTrace (W * (L*R))/basisTrace W).re
  change L*W = _ • (W*L) at he
  rw [←mul_assoc,cyclic _ L,←mul_assoc,he,scalar_mul,trace_smul,mul_assoc,
    mul_div_assoc,Complex.re_ofReal_mul]

theorem product_ladder (h : B*C-C*B = Complex.I • A) :
    (B+Complex.I • C)*(B-Complex.I • C) = B^2+C^2+A ∧
    (B-Complex.I • C)*(B+Complex.I • C) = B^2+C^2-A := by
  constructor
  · rw [add_mul,mul_sub,mul_sub,mul_scalar,mul_scalar,scalar_mul,scalar_mul,smul_smul,
      Complex.I_mul_I,sub_eq_iff_eq_add.mp h,smul_add,smul_smul,Complex.I_mul_I,sq,sq]
    module
  · rw [sub_mul,mul_add,mul_add,mul_scalar,mul_scalar,scalar_mul,scalar_mul,smul_smul,
      Complex.I_mul_I,sub_eq_iff_eq_add.mp h,smul_add,smul_smul,Complex.I_mul_I,sq,sq]
    module

theorem fluctuation (ha : Commute K A) (hb : Commute K B) (hc : Commute K C)
    (hab : A*B-B*A = Complex.I • C) (hbc : B*C-C*B = Complex.I • A)
    (hca : C*A-A*C = Complex.I • B) (a β : ℝ) :
    let T := K + ((-a:ℝ):ℂ) • A
    2*(Real.exp (β*a)-1)*gibbs T (B^2) β =
      (Real.exp (β*a)+1)*gibbs T A β := by
  intro T
  have ht : Commute T A := ha.add_left (HybridQuench.commute_scalar (Commute.refl _) _)
  have he := equal_moments T B C A ht hab hca β
  have hl : (B-Complex.I • C)*A - A*(B-Complex.I • C) = B-Complex.I • C := by
    rw [sub_mul,mul_sub,scalar_mul,mul_scalar,sub_eq_iff_eq_add.mp hab,
      sub_eq_iff_eq_add.mp hca,smul_add,smul_smul,Complex.I_mul_I]
    module
  have hk : Commute K (B-Complex.I • C) :=
    hb.sub_right (HybridQuench.commute_scalar hc.symm _).symm
  have hh : (B-Complex.I • C)*T-T*(B-Complex.I • C) = ((-a:ℝ):ℂ) • (B-Complex.I • C) := by
    rw [show T = _ from rfl,mul_add,add_mul,mul_scalar,scalar_mul,hk.eq,
      add_sub_add_left_eq_sub,←scalar_sub,hl]
  have hs := step_balance (R:=B+Complex.I • C) hh β
  rw [(product_ladder hbc).1,(product_ladder hbc).2,gibbs_add,gibbs_sub,gibbs_add,←he] at hs
  linarith only [hs]

theorem planar_commute (hK : Rotational K) (x y : ℝ) : Commute K (planar N x y) :=
  (HybridQuench.commute_scalar hK.x.symm _).symm.add_right
    (HybridQuench.commute_scalar hK.y.symm _).symm

theorem bracket_z (N : ℕ) (x y : ℝ) :
    jz N * planar N x y - planar N x y * jz N = Complex.I • planar N (-y) x := by
  have hy : jy N * jz N - jz N * jy N = Complex.I • jx N := (spin_algebra N).2.1
  have hz : jz N * jx N - jx N * jz N = Complex.I • jy N := (spin_algebra N).2.2
  simp only [planar,Complex.ofReal_neg,add_mul,mul_add,scalar_mul,mul_scalar,
    sub_eq_iff_eq_add.mp hy,sub_eq_iff_eq_add.mp hz]
  module

theorem centered_plane (n : ℕ) (J ω β : ℝ) (h : x^2+y^2=1) :
    let T := H n J ω x y
    gibbs T (planar (2*n) (-y) x) β = 0 ∧ gibbs T (jz (2*n)) β = 0 ∧
    gibbs T ((planar (2*n) (-y) x)^2) β = gibbs T (jz (2*n)^2) β := by
  intro T
  have ht : Commute T (planar (2*n) x y) :=
    (planar_commute (magnet_rotational n J) _ _).add_left
      (HybridQuench.commute_scalar (Commute.refl _) _)
  have hs : Commute T (planar (2*n) x y) := ht
  refine ⟨zero_of_bracket ht (bracket_z _ _ _) _,?_,equal_moments _ _ _ _ hs
    (bracket _ h) (bracket_z _ _ _) _⟩
  have he : -(planar (2*n) (-y) x)*planar (2*n) x y -
      planar (2*n) x y * -(planar (2*n) (-y) x) = Complex.I • jz (2*n) := by
    rw [←bracket (2*n) h]
    apply ContinuousLinearMap.ext
    intro v
    simp only [sub_apply,mul_apply_eq_comp,neg_apply,map_neg]
    abel
  exact zero_of_bracket ht he β

theorem transverse_identity (n : ℕ) (J ω β : ℝ) (h : x^2+y^2=1) :
    let T := H n J ω x y
    2*(Real.exp (β*ω/volume n)-1)*gibbs T (jz (2*n)^2) β =
      (Real.exp (β*ω/volume n)+1)*gibbs T (planar (2*n) x y) β := by
  intro T
  have hk := magnet_rotational n J
  have ht := fluctuation (planar_commute hk _ _) (planar_commute hk _ _) hk.z
    (bracket _ h) (normal _ _ _) (bracket_z _ _ _) (ω/volume n) β
  dsimp only at ht
  rw [←neg_div,←mul_div_assoc] at ht
  rw [←(centered_plane n J ω β h).2.2]
  exact ht

end Squeezing.AuxiliaryBlock
