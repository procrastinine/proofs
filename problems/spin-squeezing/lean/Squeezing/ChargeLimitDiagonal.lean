module

public import Squeezing.ChargeLimitFilter
public import Squeezing.GraphEnergyMeanLevel
public import Squeezing.ChargeWave

@[expose] public section

/-!
# A spin component above a charge threshold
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

def avg (N : ℕ) (f : ℝ → ℝ) :=
  (∑ b : Config N, f (bathCharge b/2))/(2:ℝ)^N

theorem avg_le (N : ℕ) (h : ∀ m, f m ≤ g m) : avg N f ≤ avg N g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ => h _) (by positivity)

theorem avg_const (N : ℕ) (c : ℝ) : avg N (fun _ => c) = c := by
  simp [avg,Config]

theorem avg_mul (N : ℕ) (f : ℝ → ℝ) (c : ℝ) :
    avg N (fun m => c*f m) = c*avg N f := by
  rw [avg,avg,←Finset.mul_sum,mul_div_assoc]

theorem flat (b x : Config N) : ‖ket b x‖^2 = 1/(2:ℝ)^N := by
  have hh (z t : Bool) : ‖ThermalQuench.basisPhase z t‖ = 1 := by
    cases z <;> cases t <;> norm_num [ThermalQuench.basisPhase,ThermalQuench.sgn]
  rw [ket_coord,norm_mul,norm_prod]
  simp only [hh,Finset.prod_const_one,one_mul]
  change ‖(((Real.sqrt (Fintype.card (Config N):ℝ))⁻¹:ℝ):ℂ)‖^2 = _
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,inv_pow,Real.sq_sqrt (by positivity)]
  simp [Config]

theorem flat_level (b : Config N) (f : ℝ → ℝ) :
    expval (profile N f) (ket b) = avg N f := by
  rw [expval,PiLp.inner_apply,Complex.re_sum,avg,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (((f (bathCharge i/2):ℂ)*ket b i)*star (ket b i)).re = _
  rw [mul_assoc,mul_comm (ket b i),show star (ket b i) = (starRingEnd ℂ) (ket b i) from rfl,
    ←Complex.normSq_eq_conj_mul_self,Complex.re_ofReal_mul,Complex.ofReal_re,
    Complex.normSq_eq_norm_sq,flat,mul_one_div]

theorem mean_profile (N : ℕ) (f : ℝ → ℝ) (p : ℝ) :
    mean (state N p 0) (profile N f) = avg N f := by
  rw [Mixed.state,mixture_mean]
  simp only [average,twisted_initial,flat_level,←Finset.sum_mul,law_total,one_mul]

theorem mean_profile_x (N : ℕ) (f : ℝ → ℝ) (p : ℝ) :
    mean (state N p 0) (profile N f * jx N) = N*p/2*avg N f := by
  have he (b : Config N) :
      expval (profile N f * jx N) (ket b) =
      expval (jx N) (ket b)*avg N f := by
    rw [level_expval _ _ _ (ket_norm b) (jx_eigen b),←flat_level b f]
    rw [expval,mul_apply_eq_comp,jx_eigen,map_smul,inner_smul_right,Complex.re_ofReal_mul]
    rfl
  rw [←product_meanX N p,Mixed.state,mixture_mean,mixture_mean]
  simp only [average,twisted_initial,he,Finset.sum_mul,mul_assoc]

theorem square_filter (N : ℕ) (f : ℝ → ℝ) :
    profile N f ^ 2 = profile N (fun x => f x ^ 2) := by
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro i
  rw [sq,mul_apply_eq_comp,profile_apply,profile_apply,profile_apply,Complex.ofReal_pow,sq,mul_assoc]

theorem charge_filter (N : ℕ) (f : ℝ → ℝ) :
    profile N f * jz N * profile N f = profile N (fun x => x*f x ^ 2) := by
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro i
  change (f (bathCharge i/2):ℂ)*((∑ k, Exchange.z i k)*
    ((f (bathCharge i/2):ℂ)*v i)) = ((bathCharge i/2*f (bathCharge i/2)^2:ℝ):ℂ)*v i
  rw [ChainPhase.z_sum]
  push_cast
  ring

theorem moved_profile (hu : U ∈ unitary (Op N)) (hz : Commute U (jz N))
    (f : ℝ → ℝ) (p : ℝ) :
    mean (evolve U (state N p 0)) (profile N f) = avg N f := by
  rw [orbit_energy hu (Rotational.commute_profile hz f),mean_profile]

theorem moved_profile_x (hu : U ∈ unitary (Op N)) (hz : Commute U (jz N))
    (f : ℝ → ℝ) (p : ℝ) :
    mean (evolve U (state N p 0)) (profile N f * evolve U (jx N)) =
      N*p/2*avg N f := by
  have he := (Rotational.commute_profile hz f).symm.eq
  rw [←mean_profile_x,mean,mean,evolve,evolve,mul_assoc U,mul_assoc U,cyclic U]
  simp only [mul_assoc,(Unitary.mem_iff.mp hu).1,mul_one]
  rw [←mul_assoc (profile N f),he]
  simp only [mul_assoc,←mul_assoc (star U) U,(Unitary.mem_iff.mp hu).1,one_mul]

end Squeezing.ChargeLimit
