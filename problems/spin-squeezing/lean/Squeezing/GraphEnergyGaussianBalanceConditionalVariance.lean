module

public import Squeezing.GraphEnergyGaussianBalanceConditionalMean

@[expose] public section

/-!
# Conditional susceptibility on the ordered side

The conditional mean charge fluctuation vanishes in mean square and
the conditional variance has the same limit for all measurements in
the spin commutant, in the sense of mean absolute error.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian.Balance
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology

open Finset
section Finite
open GibbsSymmetry RotationSpectrum.Radius

variable {N : ℕ} {w : Magnet N} {β a D : ℝ}
variable {m : ℝ}
variable {X Y T : Op N}
variable {ι : Type} [Fintype ι] {f : w.Frame}


namespace Resolution

variable (s : Resolution w ι)

def conditionalVariance (f : w.Frame) (β : ℝ) (l : ι) :=
  s.conditional f β 2 l - s.conditional f β 1 l ^ 2

theorem variance_bound (hf : Lattice f) (β a v : ℝ) :
    (∑ l, s.weight β l * |s.conditionalVariance f β l-v|) ≤
      s.loss f β 2 v + 2*s.weighted f β a 2 := by
  have he (l : ι) : |s.conditionalVariance f β l-v| ≤
      |s.conditional f β 2 l-v| + s.conditional f β 1 l ^ 2 := by
    rw [conditionalVariance,sub_right_comm]
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (sq_nonneg (s.conditional f β 1 l))])
  apply (sum_le_sum (s:=univ) fun l _ =>
    mul_le_mul_of_nonneg_left (he l) (s.weight_nonneg hf β l)).trans
  simp only [mul_add,sum_add_distrib]
  exact add_le_add le_rfl (s.conditional_mean hf β a)

end Resolution

end Finite

section Limits
variable {n : ℕ → ℕ} {P : ∀ k, Mat (n k)} {J Jz β c u m θ D K : ℝ}
  {b U M Θ L R A : ℕ → ℝ}
variable {ι : ℕ → Type} [∀ i, Fintype (ι i)]

theorem small_zero (h : Tendsto (fun i => R i^2/n i) atTop (𝓝 0)) :
    Small n R 0 := by
  have hh := h.pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at hh
  exact hh.congr fun i => by ring

theorem conditional_mean_limit (hn : Tendsto n atTop atTop)
    (hr : ∀ᶠ i in atTop, Regular (P i) 0) (hg : ∀ᶠ i in atTop, Gap (P i) c)
    (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β)
    (hb : Tendsto b atTop (𝓝 β)) (hu : 4 < β*J)
    (h : Tendsto (fun i => rate (P i)^2/n i) atTop (𝓝 0))
    (f : ∀ i, (system J Jz (P i)).Frame)
    (s : ∀ i, Resolution (system J Jz (P i)) (ι i)) :
    Tendsto (fun i => ∑ l, (s i).weight (b i) l *
      (s i).conditional (f i) (b i) 1 l ^ 2) atTop (𝓝 0) := by
  have hv := (shifted_weighted_limit hn hr hg hc hz hj hβ hb hu (small_zero h) f s).const_mul 2
  rw [mul_zero] at hv
  exact squeeze_zero' (Eventually.of_forall fun i => sum_nonneg fun _ _ =>
    mul_nonneg ((s i).weight_nonneg (spin_lattice (f i) rfl) _ _) (sq_nonneg _))
    (Eventually.of_forall fun i => (s i).conditional_mean (spin_lattice (f i) rfl) _ _) hv

theorem conditional_variance_limit (hn : Tendsto n atTop atTop)
    (hr : ∀ᶠ i in atTop, Regular (P i) 0) (hg : ∀ᶠ i in atTop, Gap (P i) c)
    (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β)
    (hb : Tendsto b atTop (𝓝 β)) (hu : 4 < β*J)
    (h : Tendsto (fun i => rate (P i)^2/n i) atTop (𝓝 0))
    (f : ∀ i, (system J Jz (P i)).Frame)
    (s : ∀ i, Resolution (system J Jz (P i)) (ι i)) :
    Tendsto (fun i => ∑ l, (s i).weight (b i) l *
      |(s i).conditionalVariance (f i) (b i) l-1/(β*(J-Jz))|) atTop (𝓝 0) := by
  have h₁ := shifted_conditional_limit hn hr hg hc hz hj hβ hb hu (small_zero h) f s
  have h₂ := (shifted_weighted_limit hn hr hg hc hz hj hβ hb hu (small_zero h) f s).const_mul 2
  have hv := h₁.add h₂
  simp only [TiltedSpin.gaussian,Nat.cast_zero,zero_add,one_mul,mul_one,mul_zero] at hv
  exact squeeze_zero' (Eventually.of_forall fun i => sum_nonneg fun _ _ =>
    mul_nonneg ((s i).weight_nonneg (spin_lattice (f i) rfl) _ _) (abs_nonneg _))
    (Eventually.of_forall fun i => (s i).variance_bound (spin_lattice (f i) rfl) _ _ _) hv

end Limits


end Squeezing.GraphEnergy.Gaussian.Balance
