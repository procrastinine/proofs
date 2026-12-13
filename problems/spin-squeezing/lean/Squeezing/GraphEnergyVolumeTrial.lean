module

public import Squeezing.GraphEnergyVolumeProjection
public import Squeezing.GraphEnergyVolumeTest

@[expose] public section

/-!
# Faithful planar product trials

Changing the planar direction changes the measurement basis but
preserves the product probabilities. Consequently the entropy is
the usual binary entropy and distinct-site moments factor.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Volume
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace
open Finset

open Exchange ThermalQuench GraphDynamics GibbsSymmetry
variable {N : ℕ} {x y p β J Jz : ℝ} {A : Single} {i j : Fin N}
variable {P : Mat N}
variable {r : ℝ} {b : OrthonormalBasis (Config N) ℂ (Space N)}


def trial (b : OrthonormalBasis (Config N) ℂ (Space N)) (p : ℝ) :=
  Velocity.spectral b (Mixed.law p)

def logTrial (b : OrthonormalBasis (Config N) ℂ (Space N)) (p : ℝ) :=
  Velocity.spectral b (fun z => Real.log (Mixed.law p z))

theorem prob_pos (hp : |p| < 1) (z : Config N) : 0 < Mixed.law p z := by
  simpa only [Real.tanh_artanh (show p ∈ Set.Ioo (-1:ℝ) 1 from abs_lt.mp hp)] using
    law_positive (Real.artanh p) z

def trialFrame (b : OrthonormalBasis (Config N) ℂ (Space N)) (hp : |p| < 1) :
    ProductEnergy.Frame (trial b p) (logTrial b p) where
  ι := Config N
  finite := inferInstance
  basis := b
  p := Mixed.law p
  pos := prob_pos hp
  sum := law_total N p
  eigen := Velocity.spectral_level _ _
  log_eigen := Velocity.spectral_level _ _

theorem trial_mean (b : OrthonormalBasis (Config N) ℂ (Space N)) (hp : |p| < 1)
    (T : Op N) : mean (trial b p) T = ∑ z, Mixed.law p z * expval T (b z) :=
  (trialFrame b hp).diagonal T

theorem trial_entropy (b : OrthonormalBasis (Config N) ℂ (Space N)) (hp : |p| < 1) :
    -mean (trial b p) (logTrial b p) = N*spinEntropy p := by
  have he (z : Config N) :
      expval (logTrial b p) (b z) = Real.log (Mixed.law p z) :=
    level_expval _ _ _ (b.norm_eq_one z) (Velocity.spectral_level b _ z)
  have hx (z : Config N) : Real.log (Mixed.law p z) =
      Real.artanh p * (∑ i, sgn (z i)) - N*Real.log (2*Real.cosh (Real.artanh p)) := by
    have hh := log_product (Real.artanh p) z
    rw [Real.tanh_artanh (show p ∈ Set.Ioo (-1:ℝ) 1 from abs_lt.mp hp),ThermalTail.level] at hh
    rw [hh]
    ring
  have hs (i : Fin N) : ∑ z : Config N, Mixed.law p z * sgn (z i) = p := law_sign p i
  rw [trial_mean b hp]
  simp only [he,hx,mul_sub,sum_sub_distrib,←sum_mul,law_total,one_mul,
    mul_left_comm (Mixed.law p _) (Real.artanh p),←mul_sum]
  have hu : (∑ z : Config N, Mixed.law p z * (∑ i, sgn (z i))) = N*p := by
    simp only [mul_sum]
    rw [sum_comm]
    simp only [hs,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [hu,spinEntropy]
  ring

def Tilted (b : OrthonormalBasis (Config N) ℂ (Space N)) (x y : ℝ) :=
  ∀ z i, localOp (axis x y) i (b z) = (sgn (z i):ℂ) • b z

theorem Tilted.single (hb : Tilted b x y) (hp : |p| < 1)
    (ha : Projection x y A r) (i : Fin N) :
    mean (trial b p) (localOp A i) = r*p := by
  rw [trial_mean b hp]
  have hs (z : Config N) : expval (localOp A i) (b z) = r * sgn (z i) :=
    ha.single (hb z i) (b.norm_eq_one z)
  simp only [hs,mul_left_comm (Mixed.law p _) r,←mul_sum]
  exact congrArg (r * ·) (law_sign p i)

theorem Tilted.pair (hb : Tilted b x y) (hp : |p| < 1)
    (ha : Projection x y A r) (hij : i ≠ j) :
    mean (trial b p) (localOp A i*localOp A j) = (r*p)^2 := by
  rw [trial_mean b hp,mul_pow]
  have hs (z : Config N) :
      expval (localOp A i*localOp A j) (b z) = r^2 * (sgn (z i)*sgn (z j)) := by
    rw [ha.insert (hb z i) (site_commute _ _ i j hij),ha.single (hb z j) (b.norm_eq_one z)]
    ring
  simp only [hs,mul_left_comm (Mixed.law p _) (r^2),←mul_sum]
  exact congrArg (r^2 * ·) (law_pair p i j hij)

end Squeezing.GraphEnergy.Volume
