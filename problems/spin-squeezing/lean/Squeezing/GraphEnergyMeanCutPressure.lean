module

public import Squeezing.GraphEnergyMeanCutLoss

@[expose] public section

/-!
# A finite-volume pressure bound on the variance of total spin

The two pressure estimates need only be upper bounds. Spectral cuts
turn their signed first-order terms into the full squared deviation,
with an error of order the norm of the original two-body operator.
-/

noncomputable section
namespace Squeezing.GraphEnergy.MeanField
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

open GraphDynamics GraphSpin GibbsSymmetry
variable {N : ℕ} {G A ρ : Op N} {m t q : ℝ}

theorem spinError_symm (N : ℕ) (m : ℝ) : (spinError N m).toLinearMap.IsSymmetric :=
  LinearMap.IsSymmetric.sub (show (casimir N).toLinearMap.IsSymmetric from casimir_hermitian N)
    (scalar_symmetric (self_one N) _)

theorem spinError_commute (N i : ℕ) (m : ℝ) : Commute (cut N i) (spinError N m) := by
  unfold spinError
  exact (cut_commute i (Commute.refl _)).sub_right
    (HybridQuench.commute_scalar (Commute.one_left _) _).symm

theorem signed_pinch (i : ℕ) (hc : Commute (cut N i) A) :
    pinch (cut N i) A (-A) = signedCut A i := by
  have hp : cut N i * cut N i = cut N i := ContinuousLinearMap.ext (cut_id i)
  have hh : cut N i*A*cut N i = cut N i*A := by rw [mul_assoc,←hc.eq,←mul_assoc,hp]
  rw [show -A = 0-A by abel]
  simp only [pinch,signedCut,sub_mul,mul_sub,one_mul,mul_one,mul_zero,zero_mul,hh]
  rw [←hc.eq]
  abel

theorem signed_pressure (d : Density ρ) (hg : G.toLinearMap.IsSymmetric)
    (ha : A.toLinearMap.IsSymmetric) (i : ℕ) (hc : Commute (cut N i) A)
    (hp : Capped (G+(t:ℂ) • A) q) (hm : Capped (G+((-t:ℝ):ℂ) • A) q) :
    t*mean ρ (signedCut A i) ≤
      (q+Real.log 2-(d.entropy+mean ρ G))+(mean ρ G-mean ρ (pinch (cut N i) G G)) := by
  have hi : cut N i * cut N i = cut N i := ContinuousLinearMap.ext (cut_id i)
  have h := hp.pinching hm (hg.add (scalar_symmetric ha t)) (hg.add (scalar_symmetric ha (-t)))
    (cut_symm N i) hi ρ d
  have hh : ((-t:ℝ):ℂ) • A = (t:ℂ) • (-A) := by push_cast; module
  rw [pinch_add,hh,pinch_scale,signed_pinch i hc,
    mean_add,mean_scale] at h
  linarith only [h]

theorem pressure_variance (d : Density ρ) (hg : G.toLinearMap.IsSymmetric)
    (hb : Band 2 G) (hn : 0 < N) (hm₀ : 0 ≤ m) (hm₁ : m < 1/2)
    (hp : Capped (G+(t:ℂ) • spinError N m) q)
    (hm : Capped (G+((-t:ℝ):ℂ) • spinError N m) q) :
    2*t*mean ρ ((spinError N m)^2) ≤
      2*(N:ℝ)^2*(q+Real.log 2-(d.entropy+mean ρ G)) + 10*N*‖G‖ := by
  let B := q+Real.log 2-(d.entropy+mean ρ G)
  let A := spinError N m
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  have h₁ := hp ρ d
  have h₂ := hm ρ d
  rw [mean_add,mean_scale] at h₁ h₂
  have hp' : t*mean ρ A ≤ B := by unfold B A; linarith only [h₁,hl]
  have hm' : -(t*mean ρ A) ≤ B := by unfold B A; linarith only [h₂,hl]
  have hB : 0 ≤ B := by linarith only [hp',hm']
  have hx : ∑ i ∈ Finset.range (N/2), t*(jump N i * mean ρ (signedCut A i)) ≤
      ∑ i ∈ Finset.range (N/2), (jump N i * B + jump N i *
        (mean ρ G-mean ρ (pinch (cut N i) G G))) := by
    refine Finset.sum_le_sum fun i hi => ?_
    rw [mul_left_comm,←mul_add]
    exact mul_le_mul_of_nonneg_left (signed_pressure d hg (spinError_symm N m) i
      (spinError_commute N i m) hp hm) (jump_bounds (Finset.mem_range.mp hi)).1
  rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.sum_mul] at hx
  have hc : (∑ i ∈ Finset.range (N/2), jump N i) + forwardWeight N +
      reverseWeight N m ≤ 2*(N:ℝ)^2 := jump_mass N hn hm₁ hm₀
  change _ ≤ 2*(N:ℝ)^2*B + _
  unfold A at hx hp' hm'
  linarith only [hx,cut_loss hb d,mul_le_mul_of_nonneg_right hc hB,
    mul_le_mul_of_nonneg_left hp' (forwardWeight_nonneg N),
    mul_le_mul_of_nonneg_left hm' (reverseWeight_nonneg N m),
    congrArg (t*·) (signed_mean ρ m)]

end Squeezing.GraphEnergy.MeanField
