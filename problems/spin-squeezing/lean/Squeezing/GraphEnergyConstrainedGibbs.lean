module

public import Squeezing.GraphEnergyConstrainedLaws
public import Squeezing.BinomialMoment

@[expose] public section

/-!
# A normalized Gibbs state with a charge-dependent potential
-/

noncomputable section
namespace Squeezing.GraphEnergy.Constrained
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT RotationSpectrum
open scoped InnerProductSpace

open ChargeLimit (avg)
open Finset

variable {N : ℕ} {w : Magnet N} {H σ : Op N} {β p : ℝ}


open QuarticThermal.Distance (partition boltzmann)

def score (f : w.Frame) (β : ℝ) :=
  ((-β:ℝ):ℂ) • w.H + Axial.profile N (potential f β)

def ensemble (f : w.Frame) (β : ℝ) := base (score f β) (-1)

def projection (N : ℕ) (q : ℝ) := Axial.profile N (fun y => if y=q then 1 else 0)

def unnormalized (H : Op N) (β : ℝ) := NormedSpace.exp (((-β:ℝ):ℂ) • H)

theorem FixedCharge.quadratic (h : FixedCharge σ) (a : ℝ) :
    mean σ ((a:ℂ) • (jz N)^2) = a*(N/4) := by
  rw [←Axial.profile_quadratic,h,ChargeLimit.avg_mul]
  exact congrArg (a*·) (BinomialMoment.second N)

theorem FixedCharge.second (h : FixedCharge σ) : mean σ ((jz N)^2) = N/4 := by
  have hh := h.quadratic 1
  rw [mean_scale,one_mul,one_mul] at hh
  exact hh

variable (f : w.Frame) (hq : w.Q = jz N)

theorem score_symmetric (β : ℝ) : (score f β).toLinearMap.IsSymmetric :=
  (scalar_symmetric w.hH (-β)).add (Axial.profile_symmetric _ _)

theorem density (β : ℝ) : Density (ensemble f β) := gibbs_density (score_symmetric f β) _

theorem bare_level (β : ℝ) (i : f.ι) :
    unnormalized w.H β (f.B i) = (Real.exp (-β*f.E i):ℂ) • f.B i := by
  rw [unnormalized,Complex.ofReal_exp]
  apply exp_eigen
  rw [smul_apply,f.hE,smul_smul,Complex.ofReal_mul]

include hq

theorem score_level (β : ℝ) (i : f.ι) :
    score f β (f.B i) = (energy f β i:ℂ) • f.B i := by
  rw [score,add_apply,smul_apply,f.hE,smul_smul,level f hq,←add_smul,energy,
    Complex.ofReal_add,Complex.ofReal_mul]

theorem normalized (β : ℝ) : partition (energy f β) (-1) = 1 := by
  simpa only [partition,boltzmann,neg_neg,one_mul,weight] using weight_sum f hq β

theorem probabilities (β : ℝ) (i : f.ι) :
    QuarticThermal.Distance.law (energy f β) (-1) i = weight f β i := by
  rw [QuarticThermal.Distance.law,normalized f hq,div_one,boltzmann,neg_neg,one_mul,weight]

theorem means (β : ℝ) (A : Op N) :
    mean (ensemble f β) A = ∑ i, weight f β i * expval A (f.B i) := by
  let _ := f.inhabited
  rw [ensemble,base_mean (score_symmetric f β),Velocity.gibbs_basis (score_level f hq β)]
  simp only [probabilities f hq]

theorem charge (β : ℝ) : FixedCharge (ensemble f β) := by
  intro g
  rw [means f hq,←weighted f hq β g]
  exact sum_congr rfl fun i _ => congrArg (weight f β i * ·)
    (level_expval _ _ _ (f.B.norm_eq_one i) (level f hq g i))

theorem eigen (β : ℝ) (i : f.ι) :
    ensemble f β (f.B i) = (weight f β i:ℂ) • f.B i := by
  let _ := f.inhabited
  rw [ensemble,base,mul_apply_eq_comp,Ward.root_level (score_level f hq β),map_smul,
    Ward.root_level (score_level f hq β),smul_smul,←sq,←Complex.ofReal_pow,
    Real.sq_sqrt (QuarticThermal.Distance.law_pos _ _ _).le,probabilities f hq]

theorem projection_level (q : ℝ) (i : f.ι) :
    projection N q (f.B i) = if f.charge i=q then f.B i else 0 := by
  rw [projection,level f hq]
  split <;> simp

theorem partition_trace (β q : ℝ) :
    (basisTrace (projection N q * unnormalized w.H β)).re = blockZ f β q := by
  rw [Ward.trace_basis _ f.B,Complex.re_sum,blockZ]
  refine sum_congr rfl fun i _ => level_expval (projection N q * unnormalized w.H β)
    _ _ (f.B.norm_eq_one i) ?_
  rw [mul_apply_eq_comp,bare_level f,map_smul,projection_level f hq]
  split <;> simp

/-- On each charge sector this is exactly the ordinary Gibbs weight,
renormalized to carry the specified binomial mass. -/
theorem projected (β q : ℝ) :
    projection N q * ensemble f β =
      ((mass N q/blockZ f β q:ℝ):ℂ) • (projection N q * unnormalized w.H β) := by
  apply Velocity.on_basis f.B
  intro i
  rw [mul_apply_eq_comp,smul_apply,mul_apply_eq_comp,eigen f hq,bare_level f,
    map_smul,map_smul,projection_level f hq,smul_smul]
  split
  · next he =>
      rw [weight_eq f hq,he,←Complex.ofReal_mul,mul_comm (mass _ _ / _),←mul_div_assoc]
  simp

end Squeezing.GraphEnergy.Constrained
