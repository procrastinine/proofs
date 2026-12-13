module

public import Squeezing.GraphEnergyConstrainedVariational
public import Squeezing.GraphEnergyGaussianBalancePacketTwirl
public import Squeezing.SharpPressureEntropy

@[expose] public section

/-!
# Entropy of the product trial after averaging over the angle
-/

noncomputable section
namespace Squeezing.GraphEnergy.Constrained
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT RotationSpectrum
open scoped InnerProductSpace

open ChargeLimit (avg)
open Finset

variable {N : ℕ} {w : Magnet N} {H σ : Op N} {β p : ℝ}


open Gaussian.Balance (spin_lattice site_injective slice_level)
open Gaussian.Balance.Packet (twirl twirl_dual C C_star C_commute C_slice C_charge)
open GibbsSymmetry

theorem twirl_density (d : Density σ) : Density (twirl σ) := by
  refine ⟨?_,?_⟩
  · apply sum_nonneg
    intro j _
    have hs : (C N j).toLinearMap.IsSymmetric := Axial.profile_symmetric _ _
    have hh := sandwich_symmetric hs d.symmetric
    refine ContinuousLinearMap.nonneg_iff_isPositive.mpr ⟨hh,fun v => ?_⟩
    change 0 ≤ (⟪(C N j*σ*C N j) v,v⟫_ℂ).re
    rw [show ⟪(C N j*σ*C N j) v,v⟫_ℂ = ⟪v,(C N j*σ*C N j) v⟫_ℂ from hh v v]
    exact (d.nonneg _).trans_eq (sandwich_form hs σ v).symm
  simpa only [mul_one,d.trace] using twirl_dual σ (Commute.one_right _)

theorem twirl_commute (σ : Op N) : Commute (twirl σ) (jz N) := by
  apply Commute.sum_left
  intro j _
  change C N j*σ*C N j*jz N = jz N*(C N j*σ*C N j)
  rw [mul_assoc _ (C N j) _,(C_commute j (Commute.refl _)).eq,
    ←mul_assoc (jz N),←mul_assoc (jz N),C_charge,mul_scalar,scalar_mul,scalar_mul]

theorem twirl_charge (h : FixedCharge σ) : FixedCharge (twirl σ) := by
  intro g
  rw [←h g,mean,mean,twirl_dual σ (Axial.profile_charge _ _).symm]

theorem twirl_diagonal (f : w.Frame) (hq : w.Q = jz N) (σ : Op N) (i : f.ι) :
    expval (twirl σ) (f.B i) = expval σ (f.B i) := by
  have hs (j) : (C N j).toLinearMap.IsSymmetric := Axial.profile_symmetric _ _
  have hh : expval (twirl σ) (f.B i) =
      ∑ j ∈ range (N+1), expval (C N j*σ*C N j) (f.B i) := by
    simp only [expval,twirl,sum_apply,inner_sum,Complex.re_sum]
  rw [hh]
  obtain ⟨j,hj,he⟩ := spin_lattice f hq i
  simp_rw [sandwich_form (hs _),C_slice f hq,slice_level]
  rw [sum_eq_single_of_mem j hj,ite_eq_left he]
  intro k _ hk
  rw [ite_eq_right (fun hx => hk (site_injective N (hx.symm.trans he)))]
  simp [expval]

theorem twirl_entropy (d : Density σ) : d.entropy ≤ (twirl_density d).entropy := by
  let w := magnet (twirl σ) (twirl_density d).symmetric (twirl_commute _)
  let f := w.frame
  have hh := SharpPressure.measurement d (zero_symm N) f.B
  have he (i : f.ι) : expval σ (f.B i) = f.E i :=
    (twirl_diagonal f rfl σ i).symm.trans
      (level_expval (twirl σ) _ _ (f.B.norm_eq_one i) (f.hE i))
  rw [Density.entropy_in (twirl_density d) (b:=f.B) (E:=f.E) f.hE]
  simp only [SharpPressure.divTerm,NormedSpace.exp_zero,eval_one,f.B.norm_eq_one,
    one_pow,Real.log_one,sub_zero,he,mean_zero,sub_zero] at hh
  rw [←neg_le_neg_iff,←sum_neg_distrib]
  simpa only [Real.negMulLog,neg_mul,neg_neg] using hh

theorem twirled_trial (f : w.Frame) (hq : w.Q = jz N) (β : ℝ) (d : Density σ)
    (hs : FixedCharge σ) :
    d.entropy - β*mean σ w.H ≤ (twirl_density d).entropy - β*mean (twirl σ) w.H ∧
    (twirl_density d).entropy - β*mean (twirl σ) w.H ≤ pressure f β := by
  refine ⟨?_,variational f hq β (twirl_density d) (twirl_charge hs)⟩
  have hc := w.conserved.symm
  rw [hq] at hc
  rw [mean,mean,twirl_dual σ hc]
  exact sub_le_sub (twirl_entropy d) le_rfl

end Squeezing.GraphEnergy.Constrained
