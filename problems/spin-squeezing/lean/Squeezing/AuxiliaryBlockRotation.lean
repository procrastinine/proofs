module

public import Squeezing.LayerMagnet
public import Squeezing.VelocitySeries
public import Squeezing.GibbsSymmetry

@[expose] public section

/-!
# Rotating a collective field to the charge axis

An exact quarter turn about the orthogonal axis identifies a planar
field with the charge operator. We prove the intertwining identities
by exponentiating the two ladder relations. Cyclicity of trace then
transfers Gibbs expectations without choosing new eigenvectors.
-/

noncomputable section
namespace Squeezing.AuxiliaryBlock

open ChainOperators Exchange HybridCasimir HybridGibbs Conjecture Velocity

variable {N : ℕ} {A B C U V : Op N} {x y : ℝ}

theorem scalar (h : SemiconjBy U A B) (z : ℂ) : SemiconjBy U (z • A) (z • B) := by
  rw [SemiconjBy,GibbsSymmetry.mul_scalar,GibbsSymmetry.scalar_mul,h.eq]

theorem exp_intertwines (h : SemiconjBy U A B) :
    SemiconjBy U (NormedSpace.exp A) (NormedSpace.exp B) := by
  rw [←(NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) A).tsum_eq,
    ←(NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) B).tsum_eq]
  exact SemiconjBy.tsum_right U (NormedSpace.expSeries_summable' A)
    (NormedSpace.expSeries_summable' B) (fun n => (h.pow_right n).smul_right _)

theorem trace_transfer (h : SemiconjBy U A B) (hu : U*V = 1) (hv : V*U = 1) :
    basisTrace A = basisTrace B := by
  have hc : basisTrace (U*(A*V)) = basisTrace ((A*V)*U) := by
    rw [trace_eq,trace_eq]
    exact LinearMap.trace_mul_comm ℂ U.toLinearMap (A*V).toLinearMap
  rwa [←mul_assoc,h.eq,mul_assoc,hu,mul_one,mul_assoc,hv,mul_one,eq_comm] at hc

theorem gibbs_transfer {D : Op N} (h : SemiconjBy U A B) (hc : SemiconjBy U C D)
    (hu : U*V = 1) (hv : V*U = 1) (β : ℝ) : gibbs A C β = gibbs B D β := by
  have he := exp_intertwines (scalar h (-(β:ℂ)))
  simp only [gibbs,trace_transfer (he.mul_right hc) hu hv,trace_transfer he hu hv]

theorem exp_shift (A : Op N) (z : ℂ) :
    NormedSpace.exp (A + z • (1 : Op N)) = z.exp • NormedSpace.exp A := by
  rw [←Algebra.algebraMap_eq_smul_one]
  have hc : Commute (algebraMap ℂ (Op N) z) A := Algebra.commutes z A
  rw [add_comm,NormedSpace.exp_add_of_commute_of_mem_ball (𝕂:=ℂ) hc
    (by rw [NormedSpace.expSeries_radius_eq_top,Metric.eball_top_eq_univ]; exact Set.mem_univ _)
    (by rw [NormedSpace.expSeries_radius_eq_top,Metric.eball_top_eq_univ]; exact Set.mem_univ _),
    ←NormedSpace.algebraMap_exp_comm,←Complex.exp_eq_exp_ℂ,←Algebra.smul_def]

theorem shifted {c : ℂ} (h : A*B-B*A = c • A) (z : ℂ) :
    A * expo B z = (z*c).exp • (expo B z * A) := by
  have hc : SemiconjBy A (z • B) (z • B + (z*c) • (1 : Op N)) := by
    rw [SemiconjBy,add_mul,GibbsSymmetry.scalar_mul,GibbsSymmetry.scalar_mul,GibbsSymmetry.mul_scalar,
      one_mul,sub_eq_iff_eq_add.mp h,smul_add,smul_smul,add_comm]
  have he := (exp_intertwines hc).eq
  rw [exp_shift,GibbsSymmetry.scalar_mul] at he
  exact he

def quarter : ℂ := -(Real.pi:ℂ)/2*Complex.I

theorem inverse_turn (B : Op N) (z : ℂ) : expo B z * expo B (-z) = 1 := by
  rw [←expo_add,add_neg_cancel,expo_zero]

theorem quarter_turn (hab : A*B-B*A = Complex.I • C)
    (hbc : B*C-C*B = Complex.I • A) : A * expo B quarter = expo B quarter * C := by
  have hp : (A + Complex.I • C)*B - B*(A + Complex.I • C) =
      (1:ℂ) • (A + Complex.I • C) := by
    rw [add_mul,mul_add,GibbsSymmetry.scalar_mul,GibbsSymmetry.mul_scalar,sub_eq_iff_eq_add.mp hab,
      sub_eq_iff_eq_add.mp hbc,smul_add,smul_smul,Complex.I_mul_I]
    module
  have hm : (A - Complex.I • C)*B - B*(A - Complex.I • C) =
      (-1:ℂ) • (A - Complex.I • C) := by
    rw [sub_mul,mul_sub,GibbsSymmetry.scalar_mul,GibbsSymmetry.mul_scalar,sub_eq_iff_eq_add.mp hab,
      sub_eq_iff_eq_add.mp hbc,smul_add,smul_smul,Complex.I_mul_I]
    module
  have h₁ := shifted hp quarter
  have h₂ := shifted hm quarter
  have hq : quarter.exp = -Complex.I := Complex.exp_neg_pi_div_two_mul_I
  have hq' : (-quarter).exp = Complex.I := by
    rw [show -quarter = (Real.pi:ℂ)/2*Complex.I by unfold quarter; ring,
      Complex.exp_pi_div_two_mul_I]
  rw [mul_one,hq,add_mul,mul_add,GibbsSymmetry.scalar_mul,GibbsSymmetry.mul_scalar,smul_add,smul_smul,
    neg_mul,Complex.I_mul_I] at h₁
  rw [mul_neg_one,hq',sub_mul,mul_sub,GibbsSymmetry.scalar_mul,GibbsSymmetry.mul_scalar,smul_sub,smul_smul,
    Complex.I_mul_I] at h₂
  calc
      _ = ((1:ℂ)/2) • ((A * expo B quarter + Complex.I • (C * expo B quarter)) +
          (A * expo B quarter - Complex.I • (C * expo B quarter))) := by module
      _ = _ := by rw [h₁,h₂]; module

def planar (N : ℕ) (x y : ℝ) := (x:ℂ) • jx N + (y:ℂ) • jy N

theorem bracket (N : ℕ) (h : x^2+y^2=1) :
    planar N x y * planar N (-y) x - planar N (-y) x * planar N x y =
      Complex.I • jz N := by
  have he : (x:ℂ)^2+(y:ℂ)^2=1 := by exact_mod_cast h
  have hx : jx N * jy N - jy N * jx N = Complex.I • jz N := (spin_algebra N).1
  calc
    _ = ((x:ℂ)^2+(y:ℂ)^2) • (jx N * jy N - jy N * jx N) := by
      simp only [planar,Complex.ofReal_neg,add_mul,mul_add,GibbsSymmetry.scalar_mul,GibbsSymmetry.mul_scalar]
      module
    _ = _ := by rw [he,one_smul,hx]

theorem normal (N : ℕ) (x y : ℝ) :
    planar N (-y) x * jz N - jz N * planar N (-y) x = Complex.I • planar N x y := by
  have hy : jy N * jz N - jz N * jy N = Complex.I • jx N := (spin_algebra N).2.1
  have hz : jz N * jx N - jx N * jz N = Complex.I • jy N := (spin_algebra N).2.2
  simp only [planar,Complex.ofReal_neg,add_mul,mul_add,GibbsSymmetry.scalar_mul,GibbsSymmetry.mul_scalar,
    sub_eq_iff_eq_add.mp hy,sub_eq_iff_eq_add.mp hz]
  module

theorem rotation (N : ℕ) (h : x^2+y^2=1) :
    SemiconjBy (expo (planar N (-y) x) quarter) (jz N) (planar N x y) :=
  (quarter_turn (bracket N h) (normal N x y)).symm

end Squeezing.AuxiliaryBlock
