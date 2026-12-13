module

public import Squeezing.ChargeLimitDiagonal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

@[expose] public section

/-!
# The finite binomial exponential moment
-/

noncomputable section
namespace Squeezing.ChargeLimit
open ChainOperators Conjecture GuardHilbert HybridGibbs Mixed MixedNoise
open GraphEnergy GraphEnergy.Thermal GraphEnergy.MeanField ProductEnergy
open Velocity hiding prepared
open Velocity.Pointer TowerIdentity
open Ward hiding ad
open scoped InnerProductSpace
open GibbsSymmetry Exchange FieldRotation HybridProduct SignedReadout ThermalTail SpinBath OAT
open Filter
open scoped Topology
variable {N : ℕ} {σ L R A B G T U F H : Op N} {p x h s t b z C u v q : ℝ}

open Axial (profile profile_apply profile_symmetric)
variable {f g : ℝ → ℝ}

theorem avg_add (N : ℕ) (f g : ℝ → ℝ) :
    avg N (fun m => f m + g m) = avg N f + avg N g := by
  rw [avg,avg,avg,Finset.sum_add_distrib,add_div]

theorem mgf (N : ℕ) (a : ℝ) :
    avg N (fun m => Real.exp (a*(2*m/Real.sqrt N))) = Real.cosh (a/Real.sqrt N)^N := by
  let t := a/Real.sqrt N
  let f (_ : Fin N) (b : Bool) := Real.exp (t*(if b then 1 else -1))
  have hh (x : Config N) : Real.exp (a*(2*(bathCharge x/2)/Real.sqrt N)) =
      ∏ i, f i (x i) := by
    simp only [f,←Real.exp_sum,←Finset.mul_sum,t,SpinBath.bathCharge]
    congr 1
    ring
  have h₁ (i : Fin N) : ∑ b, f i b = 2 * Real.cosh t := by
    simp [f,Real.cosh_eq]
    ring
  simp only [avg,hh]
  rw [←Fintype.prod_sum f]
  simp only [h₁,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    mul_pow,t]
  field_simp

theorem mgf_upper (hn : 0 < (N:ℝ)) (a : ℝ) :
    avg N (fun m => Real.exp (a*(2*m/Real.sqrt N))) ≤ Real.exp (a^2/2) := by
  rw [mgf]
  refine (pow_le_pow_left₀ (Real.cosh_pos _).le (Real.cosh_le_exp_half_sq _) N).trans_eq ?_
  rw [←Real.exp_nat_mul,div_pow,Real.sq_sqrt hn.le]
  congr 1
  field_simp

theorem log_upper_inv {x : ℝ} (hx : 0 ≤ x) : x-x^2 ≤ Real.log (1+x) := by
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < (1+x)⁻¹)
  rw [Real.log_inv] at h
  refine le_trans (b:=1-(1+x)⁻¹) ?_ (by linarith only [h])
  field_simp
  nlinarith only [pow_nonneg hx 3]

theorem log_cosh_lower {x : ℝ} (hx : 0 ≤ x) :
    x^2/2-x^4/2 ≤ Real.log (Real.cosh x) := by
  have he := pow_le_pow_left₀ hx (Real.self_le_sinh_iff.mpr hx) 2
  have h := (log_upper_inv (sq_nonneg x)).trans (Real.log_le_log (by positivity)
    (show 1+x^2 ≤ Real.cosh x^2 by rw [Real.cosh_sq']; gcongr))
  rw [Real.log_pow,Nat.cast_ofNat] at h
  linarith only [h]

theorem mgf_lower (hn : 0 < (N:ℝ)) (ha : 0 ≤ x) :
    Real.exp (x^2/2-x^4/(2*N)) ≤ avg N (fun m => Real.exp (x*(2*m/Real.sqrt N))) := by
  rw [mgf,←Real.le_log_iff_exp_le (pow_pos (Real.cosh_pos _) _),Real.log_pow]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (log_cosh_lower (div_nonneg ha (Real.sqrt_nonneg (N:ℝ)))) hn.le)
  rw [div_pow,div_pow,show Real.sqrt N ^4 = (Real.sqrt N ^2)^2 by ring,
    Real.sq_sqrt hn.le]
  field_simp

end Squeezing.ChargeLimit
