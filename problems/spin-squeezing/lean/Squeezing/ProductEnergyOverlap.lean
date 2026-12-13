module

public import Squeezing.ProductEnergyOrientation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# Summable overlaps of the square roots

The square root of a polarized product has half the field and one
scalar normalization. Its trace overlap with a second orientation
decays as a Gaussian in their angle on a unit arc. Thus a mesh of
order √N has bounded overlap per orientation.
-/

noncomputable section
namespace Squeezing.ProductEnergy

open ChainOperators Conjecture GuardHilbert HybridGibbs Mixed MixedNoise
open GraphEnergy.MeanField ThermalTail HybridProduct Velocity GibbsSymmetry

variable {N : ℕ} {A ρ U : Op N} {h : ℝ}

def half (A : Op N) := NormedSpace.exp (((1/2:ℝ):ℂ) • A)

theorem half_level {v : Space N} {x : ℝ} (he : A v = (x:ℂ) • v) :
    half A v = (Real.exp (x/2):ℂ) • v := by
  have hu : (((1/2:ℝ):ℂ) • A) v = ((x/2:ℝ):ℂ) • v := by
    rw [smul_apply,he,smul_smul,←Complex.ofReal_mul,show (1/2:ℝ)*x=x/2 by ring]
  rw [half,exp_eigen _ _ _ hu,←Complex.ofReal_exp]

theorem Frame.half_transport (a : Frame ρ A) (hu : U ∈ unitary (Op N)) :
    half (evolve U A) = evolve U (half A) := by
  apply on_basis (a.transport hu).basis
  intro i
  rw [half_level ((a.transport hu).log_eigen i)]
  exact (evolve_level hu (half_level (a.log_eigen i))).symm

def spinLog (N : ℕ) (h : ℝ) :=
  ((2*h:ℝ):ℂ) • jx N - ((N*Real.log (2*Real.cosh h):ℝ):ℂ) • (1 : Op N)

def orientedLog (N : ℕ) (h θ : ℝ) := evolve (turn N θ) (spinLog N h)

def orientedFrame (N : ℕ) (h θ : ℝ) :
    Frame (oriented N (Real.tanh h) θ) (orientedLog N h θ) :=
  (product_frame N h).transport (turn_unitary N θ)

def halfScale (h : ℝ) := Real.exp (Real.log (2*Real.cosh (h/2)) -
  Real.log (2*Real.cosh h)/2)

theorem half_product (N : ℕ) (h : ℝ) :
    half (spinLog N h) = ((halfScale h ^ N:ℝ):ℂ) • state N (Real.tanh (h/2)) 0 := by
  obtain ⟨b,hb⟩ := ket_basis N
  apply on_basis b
  intro i
  rw [hb,spinLog,half_level (product_eigen h i),smul_apply,state_ket,smul_smul,
    ←Complex.ofReal_mul,halfScale,←Real.exp_nat_mul]
  conv_rhs => rw [←Real.exp_log (law_positive (h/2) i)]
  rw [←Real.exp_add,log_product,log_product]
  congr 3
  ring

theorem half_oriented (N : ℕ) (h θ : ℝ) :
    half (orientedLog N h θ) = ((halfScale h ^ N:ℝ):ℂ) • oriented N (Real.tanh (h/2)) θ := by
  rw [orientedLog,spinLog,(product_frame N h).half_transport (turn_unitary N θ),
    ←spinLog,half_product,oriented,evolve,evolve,mul_scalar,scalar_mul]

theorem scale_identity (h : ℝ) :
    halfScale h ^ 2 * (1+Real.tanh (h/2)^2) = 2 := by
  have hu := Real.cosh_pos h
  have hv := Real.cosh_pos (h/2)
  have hc : Real.cosh h = Real.cosh (h/2)^2 + Real.sinh (h/2)^2 := by
    simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using Real.cosh_two_mul (h/2)
  rw [halfScale,←Real.exp_nat_mul]
  norm_num
  rw [mul_sub,show 2*(Real.log (2*Real.cosh h)/2)=Real.log (2*Real.cosh h) by ring,
    Real.exp_sub,Real.exp_log (by positivity),two_mul,Real.exp_add,Real.exp_log (by positivity),
    Real.tanh_eq_sinh_div_cosh]
  field_simp
  linarith only [hc]

theorem half_overlap (N : ℕ) (h θ φ : ℝ) :
    mean (half (orientedLog N h θ)) (half (orientedLog N h φ)) =
      ((1+Real.tanh (h/2)^2*Real.cos (θ-φ))/(1+Real.tanh (h/2)^2))^N := by
  let q := Real.tanh (h/2)
  rw [half_oriented,half_oriented,mean_scale,mean,scalar_mul,trace_smul,
    Complex.re_ofReal_mul,←mean,oriented_mean,←mul_pow,←mul_pow]
  congr 1
  change halfScale h * (halfScale h*((1+q*q*Real.cos (θ-φ))/2)) = (1+q^2*_)/(1+q^2)
  rw [eq_div_iff (by positivity)]
  have hh : halfScale h ^ 2 * (1+q^2) = 2 := scale_identity h
  linear_combination ((1+q^2*Real.cos (θ-φ))/2)*hh

def decayRate (h : ℝ) :=
  Real.tanh (h/2)^2/(1+Real.tanh (h/2)^2) * (2/Real.pi^2)

theorem decayRate_pos (hh : 0 < h) : 0 < decayRate h := by
  have ht : 0 < Real.tanh (h/2) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (by positivity)) (Real.cosh_pos _)
  unfold decayRate
  positivity

theorem half_gaussian (N : ℕ) (h θ φ : ℝ) (ht : |θ-φ| ≤ 1) :
    mean (half (orientedLog N h θ)) (half (orientedLog N h φ)) ≤
      Real.exp (-(decayRate h*N*(θ-φ)^2)) := by
  let q := Real.tanh (h/2)
  have hne : 0 ≤ Real.cos (θ-φ) := Real.cos_nonneg_of_mem_Icc
    (by obtain ⟨hl,hr⟩ := abs_le.mp ht; constructor <;> linarith [Real.pi_gt_three])
  rw [half_overlap,show -(decayRate h*N*(θ-φ)^2) =
    (N:ℝ)*(-(decayRate h*(θ-φ)^2)) by ring,Real.exp_nat_mul]
  apply pow_le_pow_left₀ (by positivity)
  apply le_trans _ (Real.add_one_le_exp _)
  have hc := Real.cos_le_one_sub_mul_cos_sq (ht.trans (by linarith [Real.pi_gt_three]))
  change (1+q^2*Real.cos (θ-φ))/(1+q^2) ≤ -(q^2/(1+q^2)*(2/Real.pi^2)*(θ-φ)^2)+1
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←neg_div,div_le_iff₀ (by positivity),
    add_mul,div_mul_cancel₀ _ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg q)]

def overlapBound (h : ℝ) := 8*(1+4/decayRate h)

theorem overlap_sum (hN : 0 < N) (hh : 0 < h) (j : Fin (steps N)) :
    ∑ i, mean (half (orientedLog N h (mesh N i))) (half (orientedLog N h (mesh N j))) ≤
      overlapBound h := by
  apply le_trans _ (mesh_gaussian hN (mesh N j) (decayRate_pos hh))
  refine Finset.sum_le_sum fun i _ => half_gaussian N h _ _ ?_
  obtain ⟨hi,hi'⟩ := mesh_bounds N i
  obtain ⟨hj,hj'⟩ := mesh_bounds N j
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Squeezing.ProductEnergy
