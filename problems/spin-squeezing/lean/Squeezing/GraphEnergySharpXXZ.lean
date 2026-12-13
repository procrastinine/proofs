module

public import Squeezing.GraphEnergySharpTorque
public import Squeezing.GraphEnergySharpProfile

@[expose] public section

/-!
# The pressure input for all-time torque estimates

The transverse torque and the squared-field source have independent
coefficients. At a fixed positive gap the extra pressure is bounded by
a constant times one plus the Frobenius square and the log volume.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Sharp
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

open GraphDynamics Layer.Thermal

variable {N : ℕ} {A : Single} {P : Mat N} {c J Jz β m t z : ℝ}

theorem capped_sources (h : Regular P 0) (hg : Gap P c) (hc : 0 < c)
    (hJz : 0 ≤ Jz) (hJ : Jz < J) (hβ : 0 < β) (hm : Phase (β*J/2) m) (hn : 0 < N)
    (ha : A = X ∨ A = Y) (ht : |t| ≤ strength J Jz β c) (hz : |z| ≤ width (β*J/2) c) :
    Capped (((-β:ℝ):ℂ) • xxz 0 J Jz P + (t:ℂ) • (1 + fields P) + (z:ℂ) • cross A Z (P-uniform N))
      (N*pressure (β*J/2) m + limit J Jz β c * rate P) := by
  have ht' := (strength_le hJ ht).1
  have hj := hJz.trans_lt hJ
  have hh := two_sources h hg hn hc (by positivity : 0 < β*J/2)
    (by positivity : 0 ≤ β*Jz/2) (by gcongr) hm.supports ha ht' hz
  rw [score_eq] at hh
  intro σ d
  have hx := hh σ d
  rw [mean_add,mean_add,mean_scale σ (fields P)] at hx
  rw [mean_add,mean_add,mean_scale σ (1+fields P),mean_add σ 1,mean_one d.trace,limit]
  linarith only [hx,le_abs_self t,ht',width_le (β*J/2) c,rate_one hn P]

theorem capped_x_fields (h : Regular P 0) (hg : Gap P c) (hc : 0 < c)
    (hJz : 0 ≤ Jz) (hJ : Jz < J) (hβ : 0 < β) (hm : Phase (β*J/2) m) (hn : 0 < N)
    (ht : |t| ≤ strength J Jz β c) (hz : |z| ≤ strength J Jz β c) :
    Capped (((-β:ℝ):ℂ) • xxz 0 J Jz P + (t:ℂ) • (1 + fields P) +
      (z:ℂ) • torque (xxz 0 J Jz (P-uniform N)) (jx N))
      (N*pressure (β*J/2) m + limit J Jz β c * rate P) := by
  have hh : |z*(Jz-J)| ≤ width (β*J/2) c := by
    rw [←neg_sub J Jz,mul_neg,abs_neg]
    exact (strength_le hJ hz).2
  rw [torque_x,smul_smul,←Complex.ofReal_mul]
  exact capped_sources h hg hc hJz hJ hβ hm hn (Or.inr rfl) ht hh

theorem capped_y_fields (h : Regular P 0) (hg : Gap P c) (hc : 0 < c)
    (hJz : 0 ≤ Jz) (hJ : Jz < J) (hβ : 0 < β) (hm : Phase (β*J/2) m) (hn : 0 < N)
    (ht : |t| ≤ strength J Jz β c) (hz : |z| ≤ strength J Jz β c) :
    Capped (((-β:ℝ):ℂ) • xxz 0 J Jz P + (t:ℂ) • (1 + fields P) +
      (z:ℂ) • torque (xxz 0 J Jz (P-uniform N)) (jy N))
      (N*pressure (β*J/2) m + limit J Jz β c * rate P) := by
  rw [torque_y,smul_smul,←Complex.ofReal_mul]
  exact capped_sources h hg hc hJz hJ hβ hm hn (Or.inl rfl) ht (strength_le hJ hz).2

theorem zero_strength (hJz : 0 ≤ Jz) (hJ : Jz < J) (hβ : 0 < β) (hc : 0 < c) :
    |(0:ℝ)| ≤ strength J Jz β c := by
  have hj := hJz.trans_lt hJ
  rw [abs_zero]
  exact (strength_pos hJ (by positivity) hc).le

theorem zero_scale_op (G : Op N) : (0:ℂ) • G = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  simp

theorem capped_x (h : Regular P 0) (hg : Gap P c) (hc : 0 < c)
    (hJz : 0 ≤ Jz) (hJ : Jz < J) (hβ : 0 < β) (hm : Phase (β*J/2) m) (hn : 0 < N)
    (hz : |z| ≤ strength J Jz β c) :
    Capped (((-β:ℝ):ℂ) • xxz 0 J Jz P + (z:ℂ) • torque (xxz 0 J Jz (P-uniform N)) (jx N))
      (N*pressure (β*J/2) m + limit J Jz β c * rate P) := by
  simpa only [Complex.ofReal_zero,zero_scale_op,add_zero] using
    capped_x_fields h hg hc hJz hJ hβ hm hn (zero_strength hJz hJ hβ hc) hz

theorem capped_y (h : Regular P 0) (hg : Gap P c) (hc : 0 < c)
    (hJz : 0 ≤ Jz) (hJ : Jz < J) (hβ : 0 < β) (hm : Phase (β*J/2) m) (hn : 0 < N)
    (hz : |z| ≤ strength J Jz β c) :
    Capped (((-β:ℝ):ℂ) • xxz 0 J Jz P + (z:ℂ) • torque (xxz 0 J Jz (P-uniform N)) (jy N))
      (N*pressure (β*J/2) m + limit J Jz β c * rate P) := by
  simpa only [Complex.ofReal_zero,zero_scale_op,add_zero] using
    capped_y_fields h hg hc hJz hJ hβ hm hn (zero_strength hJz hJ hβ hc) hz

theorem capped_fields (h : Regular P 0) (hg : Gap P c) (hc : 0 < c)
    (hJz : 0 ≤ Jz) (hJ : Jz < J) (hβ : 0 < β) (hm : Phase (β*J/2) m) (hn : 0 < N)
    (hz : |z| ≤ strength J Jz β c) :
    Capped (((-β:ℝ):ℂ) • xxz 0 J Jz P + (z:ℂ) • (1 + fields P))
      (N*pressure (β*J/2) m + limit J Jz β c * rate P) := by
  simpa only [Complex.ofReal_zero,zero_scale_op,add_zero] using
    capped_x_fields h hg hc hJz hJ hβ hm hn hz (zero_strength hJz hJ hβ hc)

theorem capped (h : Regular P 0) (hg : Gap P c) (hc : 0 < c)
    (hJz : 0 ≤ Jz) (hJ : Jz < J) (hβ : 0 < β) (hm : Phase (β*J/2) m) (hn : 0 < N) :
    Capped (((-β:ℝ):ℂ) • xxz 0 J Jz P)
      (N*pressure (β*J/2) m + limit J Jz β c * rate P) := by
  simpa only [Complex.ofReal_zero,zero_scale_op,add_zero] using
    capped_fields h hg hc hJz hJ hβ hm hn (zero_strength hJz hJ hβ hc)

end Squeezing.GraphEnergy.Sharp
