module

public import Squeezing.GraphEnergyUniformProfile

@[expose] public section

/-!
# Static control of the discounted torque and field sources
-/

noncomputable section
namespace Squeezing.GraphEnergy.Sharp
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

variable {N : ℕ} {P x y z W : Mat N} {A : Single}
  {J Jz β m c u v r a b t w q z₀ δ η D κ : ℝ}

open GraphDynamics Layer.Thermal
variable {γ : ℝ}

theorem discounted_cap (h : Regular P 0) (hg : Gap P c) (hc : 0 < c)
    (hz : 0 ≤ Jz) (hj : Jz < J) (hγ : 0 < γ) (hm : Phase (β*J/2) m) (hn : 0 < N)
    (ha : A = X ∨ A = Y) (ht : |t| ≤ strength J Jz β c) (hw : |w| ≤ width (β*J/2) c)
    (hk : 0 < κ) (hk' : κ ≤ 1) (hu : γ*J/2+κ ≤ β*J/2)
    (hr : 1+frob P ≤ r) (hl : -Real.log κ ≤ r) :
    Capped (((-γ:ℝ):ℂ) • xxz 0 J Jz P + (t:ℂ) • (1 + fields P) + (w:ℂ) • cross A Z (P-uniform N))
      (N*pressure (β*J/2) m + limit J Jz β c * r) := by
  have ht' := (strength_le hj ht).1
  have hh := discounted_sources h hg hn hc hm.positive
    (by positivity : 0 ≤ γ*Jz/2) (by gcongr) hu hm.supports ha ht' hw hk hk' hr hl
  rw [score_eq] at hh
  intro σ d
  have hx := hh σ d
  rw [mean_add,mean_add,mean_scale σ (fields P)] at hx
  rw [mean_add,mean_add,mean_scale σ (1+fields P),mean_add σ 1,mean_one d.trace,limit]
  linarith only [hx,le_abs_self t,ht',width_le (β*J/2) c,hr,frob_nonneg P]

structure Discount (P : Mat N) (J Jz β c m γ κ r : ℝ) : Prop where
  regular : Regular P 0
  gap : Gap P c
  gap_pos : 0 < c
  axial : 0 ≤ Jz
  transverse : Jz < J
  positive : 0 < γ
  phase : Phase (β*J/2) m
  size : 0 < N
  stiffness : 0 < κ
  bounded : κ ≤ 1
  room : γ*J/2+κ ≤ β*J/2
  mass : 1+frob P ≤ r
  price : -Real.log κ ≤ r

namespace Discount

variable (d : Discount P J Jz β c m γ κ r)
include d

theorem one : 1 ≤ r := (le_add_of_nonneg_right (frob_nonneg _)).trans d.mass

theorem tilt : 0 < strength J Jz β c := strength_pos d.transverse d.phase.positive d.gap_pos

theorem zero : |(0:ℝ)| ≤ strength J Jz β c := by rw [abs_zero];exact d.tilt.le

theorem capped (ha : A = X ∨ A = Y) (ht : |t| ≤ strength J Jz β c)
    (hw : |w| ≤ width (β*J/2) c) :
    Capped (((-γ:ℝ):ℂ) • xxz 0 J Jz P + (t:ℂ) • (1 + fields P) + (w:ℂ) • cross A Z (P-uniform N))
      (N*pressure (β*J/2) m + limit J Jz β c * r) :=
  discounted_cap d.regular d.gap d.gap_pos d.axial d.transverse d.positive d.phase d.size
    ha ht hw d.stiffness d.bounded d.room d.mass d.price

theorem capped_x (ht : |t| ≤ strength J Jz β c) :
    Capped (((-γ:ℝ):ℂ) • xxz 0 J Jz P + (t:ℂ) • torque (xxz 0 J Jz (P-uniform N)) (jx N))
      (N*pressure (β*J/2) m + limit J Jz β c * r) := by
  have hh : |t*(Jz-J)| ≤ width (β*J/2) c := by
    rw [←neg_sub J Jz,mul_neg,abs_neg]
    exact (strength_le d.transverse ht).2
  rw [torque_x,smul_smul,←Complex.ofReal_mul]
  simpa only [Complex.ofReal_zero,zero_scale_op,add_zero] using d.capped (Or.inr rfl) d.zero hh

theorem capped_y (ht : |t| ≤ strength J Jz β c) :
    Capped (((-γ:ℝ):ℂ) • xxz 0 J Jz P + (t:ℂ) • torque (xxz 0 J Jz (P-uniform N)) (jy N))
      (N*pressure (β*J/2) m + limit J Jz β c * r) := by
  rw [torque_y,smul_smul,←Complex.ofReal_mul]
  simpa only [Complex.ofReal_zero,zero_scale_op,add_zero] using
    d.capped (Or.inl rfl) d.zero (strength_le d.transverse ht).2

theorem capped_fields (ht : |t| ≤ strength J Jz β c) :
    Capped (((-γ:ℝ):ℂ) • xxz 0 J Jz P + (t:ℂ) • (1 + fields P))
      (N*pressure (β*J/2) m + limit J Jz β c * r) := by
  simpa only [Complex.ofReal_zero,zero_scale_op,add_zero] using
    d.capped (Or.inl rfl) ht (strength_le d.transverse d.zero).1

end Discount

end Squeezing.GraphEnergy.Sharp
