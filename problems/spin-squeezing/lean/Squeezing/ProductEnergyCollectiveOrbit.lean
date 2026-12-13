module

public import Squeezing.ProductEnergyCollectiveFourth
public import Squeezing.ProductEnergySeparation
public import Squeezing.MixedNoiseGaussian

@[expose] public section

/-!
# Comparing different orientations of the selected ensemble

Choose the rotation angles so their sines form a uniform mesh. The
y component of the selected spin then has a constant spacing on the
scale √N. The radial observable for every angle dominates the squared
deviation of that same y component from its selected value.
-/

noncomputable section
namespace Squeezing.ProductEnergy.Collective

open ChainOperators HybridCasimir HybridGibbs Conjecture Mixed MixedNoise Ward
open Velocity GibbsSymmetry GraphCost TowerIdentity FieldRotation

variable {N : ℕ} {ρ L : Op N} {m R : ℝ}

def displaced (B : Op N) (r : ℝ) := B - (r:ℂ) • (1:Op N)

theorem displaced_star {B : Op N} (hb : star B = B) (r : ℝ) :
    star (displaced B r) = displaced B r := by
  rw [displaced,star_sub B ((r:ℂ) • (1:Op N)),hb,star_smul,star_one,
    Complex.star_def,Complex.conj_ofReal]

theorem displaced_square (B : Op N) (r : ℝ) :
    displaced B r ^ 2 = B^2 - ((2*r:ℝ):ℂ) • B + ((r^2:ℝ):ℂ) • (1:Op N) := by
  rw [displaced,sq,sub_mul,mul_sub,mul_sub]
  simp only [mul_scalar,scalar_mul,mul_one,one_mul]
  rw [←sq]
  push_cast
  module

def U (N : ℕ) (θ : ℝ) := propagator (jz N) θ

theorem unitary_U (N : ℕ) (θ : ℝ) : U N θ ∈ unitary (Op N) :=
  propagator_unitary (axial_symmetric N) θ

theorem U_field (N : ℕ) (θ : ℝ) : U N θ = rot θ := by
  rw [MixedNoise.uniform_rotation,Mixed.uniform_rotation,U,neg_one_mul,neg_neg]

theorem U_x (N : ℕ) (θ : ℝ) :
    evolve (U N θ) (jx N) = (Real.cos θ:ℂ) • jx N + (Real.sin θ:ℂ) • jy N := by
  have ht : U N θ * jx N =
      ((Real.cos θ:ℂ) • jx N + (Real.sin θ:ℂ) • jy N) * U N θ := by
    rw [U_field]
    apply ContinuousLinearMap.ext
    intro v
    have he := spin_rotate θ 1 0 0 v
    rw [spin_x,mul_one,mul_one,mul_zero,mul_zero,sub_zero,add_zero,spin,
      transverse_split,Complex.ofReal_zero,zero_smul ℂ (jz N),add_zero] at he
    exact he.symm
  rw [evolve,ht,mul_assoc,(Unitary.mem_iff.mp (unitary_U N θ)).2,mul_one]

theorem rotated_fluctuation (N : ℕ) (m θ : ℝ) :
    evolve (U N θ) (fluctuationOp N m) =
      (displaced (jx N) (N*m*Real.cos θ))^2 +
      (displaced (jy N) (N*m*Real.sin θ))^2 + (jz N)^2 := by
  have he : evolve (U N θ) (casimir N) = casimir N :=
    conserved (unitary_U N θ) (propagator_commutes (Rotational.total_spin N).z.symm θ)
  have hh : ((N*m)^2:ℝ) = (N*m*Real.cos θ)^2+(N*m*Real.sin θ)^2 := by
    linear_combination -(N*m)^2 * (Real.sin_sq_add_cos_sq θ)
  rw [fluctuation_eq,evolve,mul_add,mul_sub,add_mul,sub_mul,mul_scalar,mul_scalar,
    scalar_mul,scalar_mul,mul_one,(Unitary.mem_iff.mp (unitary_U N θ)).2,←evolve,←evolve,he,
    U_x,displaced_square,displaced_square,hh,casimir,←jy]
  push_cast
  module

theorem rotated_star (N : ℕ) (m θ : ℝ) :
    star (evolve (U N θ) (fluctuationOp N m)) = evolve (U N θ) (fluctuationOp N m) := by
  rw [evolve,star_mul,star_mul,star_star,starF,mul_assoc]

theorem square_pos {B : Op N} (hb : star B = B) : 0 ≤ B^2 := by
  rw [sq]
  simpa only [hb] using Pointer.gram_nonneg B

def residual (N : ℕ) (m θ : ℝ) := displaced (jy N) (N*m*Real.sin θ)

theorem rotated_dominates (N : ℕ) (m θ : ℝ) :
    0 ≤ evolve (U N θ) (fluctuationOp N m) - (residual N m θ)^2 := by
  rw [rotated_fluctuation,residual,add_right_comm,add_sub_cancel_right]
  exact add_nonneg (square_pos (displaced_star (starX _) _)) (square_pos (starZ _))

theorem orbit_pair (d : Frame ρ L) (m θ φ : ℝ) :
    (N*m*(Real.sin φ-Real.sin θ))^2 *
      mean (half (evolve (U N θ) L)) (half (evolve (U N φ) L)) ≤
      4 * rms ρ (fluctuationOp N m) := by
  have he : residual N m θ - residual N m φ =
      ((N*m*(Real.sin φ-Real.sin θ):ℝ):ℂ) • (1:Op N) := by
    rw [residual,residual,displaced,displaced]
    push_cast
    module
  have ht := (d.transport (unitary_U N θ)).separation (d.transport (unitary_U N φ))
    (displaced_star (starY N) _) (displaced_star (starY N) _) he
    (rotated_dominates N m θ) (rotated_dominates N m φ)
    (rotated_star N m θ) (rotated_star N m φ)
  rw [rms_evolve (unitary_U N θ),rms_evolve (unitary_U N φ)] at ht
  linarith only [ht]

def angle (N : ℕ) (i : Fin (steps N)) := Real.arcsin (mesh N i)

theorem angle_sin (N : ℕ) (i : Fin (steps N)) : Real.sin (angle N i) = mesh N i := by
  obtain ⟨hl,hr⟩ := mesh_bounds N i
  exact Real.sin_arcsin (by linarith only [hl]) hr.le

end Squeezing.ProductEnergy.Collective
