module

public import Squeezing.GraphEnergyRadialOrderedGibbs

@[expose] public section

/-!
# Thermal torque and component bounds in the ordered critical window
-/

noncomputable section
namespace Squeezing.GraphEnergy.Radial
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert
open Conjecture Exchange CollectiveTraces QuarticThermal QuarticThermal.Distance
open scoped InnerProductSpace

variable {N : ℕ} {ι : Type} [Fintype ι]

open MeanField Sharp
open HybridGibbs Mixed MixedNoise Velocity.Pointer ProductEnergy GraphDynamics
open Layer.Thermal (pressure Ordered)
variable {P : Mat N} {A : Single} {u v c m J Jz β t : ℝ}

open Gaussian (step step_pos)
variable {C K τ W R : ℝ}

open Gaussian (step_normal step_sq step_le)
open DiffuseSpin (stability phase_size tiltCost tiltCost_pos)
variable {a b e w r z q s κ ξ D : ℝ}

variable {B : OrthonormalBasis ι ℂ (Space N)} {g : ι → ℝ}

open Gaussian (charge system)
open RotationSpectrum (Magnet)

variable {f : (system J Jz P).Frame}

open Velocity TowerIdentity
open WeightedTorque (Controlled fields_symmetric bounds_pair bounds_x bounds_y expval_D
  constant coefficient mismatch_thermal)
variable {T : Op N}

def amplitude (J Jz c : ℝ) := width 2 c / (1+(J-Jz))

theorem amplitude_pos (hj : Jz < J) (hc : 0 < c) : 0 < amplitude J Jz c :=
  div_pos (width_pos (by norm_num) hc) (by linarith only [hj])

theorem amplitude_le (hj : Jz < J) (hr : |r| ≤ amplitude J Jz c) :
    |r| ≤ width 2 c ∧ |r*(J-Jz)| ≤ width 2 c := by
  have hx := (le_div_iff₀ (by linarith only [hj] : 0 < 1+(J-Jz))).mp hr
  have hd := sub_pos.mpr hj
  rw [abs_mul,abs_of_pos hd]
  exact ⟨by linarith only [hx,mul_nonneg (abs_nonneg r) hd.le],
    by linarith only [hx,abs_nonneg r]⟩

def torquePrice (J Jz β c : ℝ) := coefficient (constant J Jz β) 0 1 (amplitude J Jz c)

def axisPrice (J Jz β c : ℝ) := torquePrice J Jz β c / (J-Jz)

namespace GibbsWindow
variable (h : GibbsWindow f β m c τ K t)
include h

theorem field_cap (hr : |r| ≤ amplitude J Jz c) :
    Capped (((-β:ℝ):ℂ) • xxz 0 J Jz P + (r:ℂ) • (1 + Sharp.fields P))
      (ProductEnergy.logZ (xxz 0 J Jz P) β + 1 * windowRate K c τ t) := by
  have hr' := (amplitude_le h.stronger hr).1
  have hh := h.equilibrium_sources le_rfl h.margin.le (Or.inl rfl : X=X ∨ X=Y) hr'
    (z:=0) (by rw [abs_zero]; exact (width_pos (by norm_num) h.stiffness).le)
  simp only [Complex.ofReal_zero,zero_scale_op,add_zero,MeanField.score_eq] at hh
  intro σ d
  have hx := hh σ d
  rw [mean_add,mean_scale σ (Sharp.fields P)] at hx
  rw [mean_add,mean_scale σ (1+Sharp.fields P),mean_add σ 1,mean_one d.trace,one_mul]
  linarith only [hx,h.pressure_bound,le_abs_self r,hr',width_le 2 c]

theorem budget_cap
    (hh : Capped T (N*pressure (β*J/2) m + Real.log (Real.sqrt N) + orderedPrice K c τ t)) :
    Capped T (ProductEnergy.logZ (xxz 0 J Jz P) β + 1 * windowRate K c τ t) := by
  rw [one_mul]
  exact fun σ d => (hh σ d).trans ((le_add_of_nonneg_right zero_le_one).trans h.pressure_bound)

theorem cross_cap (ha : A=X ∨ A=Y) (hs : |s| = |J-Jz|) (hr : |r| ≤ amplitude J Jz c) :
    Capped (((-β:ℝ):ℂ) • xxz 0 J Jz P +
      (r:ℂ) • ((s:ℂ) • Sharp.cross A Z (P-uniform N)))
      (ProductEnergy.logZ (xxz 0 J Jz P) β + 1 * windowRate K c τ t) := by
  rw [smul_smul,←Complex.ofReal_mul,←MeanField.score_eq]
  have h₀ : |(0:ℝ)| ≤ width 2 c := by rw [abs_zero]; exact (width_pos (by norm_num) h.stiffness).le
  have hh : |r*s| ≤ width 2 c := by
    rw [abs_mul,hs,←abs_mul]
    exact (amplitude_le h.stronger hr).2
  apply h.budget_cap
  simpa only [Complex.ofReal_zero,zero_scale_op,add_zero] using
    h.equilibrium_sources le_rfl h.margin.le ha h₀ hh

theorem component_cap (ha : Axis A) (hr : |r| ≤ amplitude J Jz c) :
    Capped (((-β:ℝ):ℂ) • xxz 0 J Jz P + (r:ℂ) • (((J-Jz:ℝ):ℂ) • component A (P-uniform N)))
      (ProductEnergy.logZ (xxz 0 J Jz P) β + 1 * windowRate K c τ t) := by
  rw [smul_smul,←Complex.ofReal_mul,←MeanField.score_eq]
  have h₀ : |(0:ℝ)| ≤ width 2 c := by rw [abs_zero]; exact (width_pos (by norm_num) h.stiffness).le
  have hs := (amplitude_le h.stronger hr).2
  apply h.budget_cap
  rcases ha with rfl|rfl|rfl
  · simpa only [V,component_scale,Complex.ofReal_zero,zero_scale_op,add_zero] using
      h.centered hs h₀ h₀
  · simpa only [V,component_scale,Complex.ofReal_zero,zero_scale_op,add_zero,zero_add] using
      h.centered h₀ hs h₀
  simpa only [V,component_scale,Complex.ofReal_zero,zero_scale_op,zero_add] using
    h.centered h₀ h₀ hs

theorem rms_single (ht : T.toLinearMap.IsSymmetric)
    (h₁ : let W := P-uniform N
          let G := ((-β:ℝ):ℂ) • xxz 0 J Jz P
          let k := constant J Jz β
          0 ≤ k ∧ ‖T‖ ≤ k*N ∧
            (∀ v : Space N, (∑ i, ‖comm T (WeightedTorque.fields W i) v‖^2) ≤
              k^2*expval (WeightedTorque.D W) v) ∧
            (∀ v : Space N, |expval (comm T (comm T G)) v| ≤ k*expval (WeightedTorque.D W) v))
    (h₂ : ∀ z, |z| ≤ amplitude J Jz c →
      Capped (((-β:ℝ):ℂ) • xxz 0 J Jz P + (z:ℂ) • T)
        (ProductEnergy.logZ (xxz 0 J Jz P) β + 1 * windowRate K c τ t)) :
    rms (base (xxz 0 J Jz P) β) T ≤ torquePrice J Jz β c * windowRate K c τ t := by
  let W := P-uniform N
  obtain ⟨hK,_,hf,hd⟩ := h₁
  have hs := amplitude_pos h.stronger h.stiffness
  have hh : Controlled T (((-β:ℝ):ℂ) • xxz 0 J Jz P) (WeightedTorque.D W) (constant J Jz β) :=
    ⟨hK,ht,scalar_symmetric (ferro_symm _ _ _) (-β),
      ⟨_,inferInstance,WeightedTorque.fields W,
        fun v => (expval_D (h.regular.symm.sub (uniform_symm N)) v).symm,hf⟩,
      fun v => (abs_le.mp (hd v)).2⟩
  exact WeightedTorque.estimate (gibbsFrame (ferro_symm J Jz P) β) hh (fields_symmetric W)
    (le_rfl : (0:ℝ) ≤ 0) zero_le_one hs h.one
    (by rw [mismatch_thermal (ferro_symm _ _ _),sub_self,abs_zero,zero_mul])
    (h₂ _ (abs_of_pos hs).le) (h₂ _ (by rw [abs_neg];exact (abs_of_pos hs).le))
    (h.field_cap (abs_of_pos hs).le)

theorem torque_bounds :
    let B := xxz 0 J Jz (P-uniform N)
    rms (base (xxz 0 J Jz P) β) (torque B (jx N)) ≤ torquePrice J Jz β c * windowRate K c τ t ∧
    rms (base (xxz 0 J Jz P) β) (torque B (jy N)) ≤ torquePrice J Jz β c * windowRate K c τ t := by
  have hx : (jx N).toLinearMap.IsSymmetric := fun _ _ => jx_symmetric _ _
  refine ⟨h.rms_single (torque_symmetric (ferro_symm _ _ _) hx) (bounds_x h.size h.regular _ _ _) ?_,
    h.rms_single (torque_symmetric (ferro_symm _ _ _) (GraphCost.conjugate_symmetric _))
      (bounds_y h.size h.regular _ _ _) ?_⟩
  · intro r hr
    rw [Sharp.torque_x]
    exact h.cross_cap (Or.inr rfl) (abs_sub_comm _ _) hr
  intro r hr
  rw [Sharp.torque_y]
  exact h.cross_cap (Or.inl rfl) rfl hr

theorem component_bound (ha : Axis A) :
    rms (base (xxz 0 J Jz P) β) (component A (P-uniform N)) ≤
      axisPrice J Jz β c * windowRate K c τ t := by
  have hb := bounds_pair h.size h.regular ha ha J Jz β (J-Jz) rfl
  dsimp only at hb
  rw [equal_cross] at hb
  have hd := gibbsFrame (ferro_symm J Jz P) β
  have ht : (component A (P-uniform N)).toLinearMap.IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (component_star ha _)
  have hh := h.rms_single (scalar_symmetric ht (J-Jz)) hb (fun _ h' => h.component_cap ha h')
  rw [ProductEnergy.rms,Ward.prepared_smul hd.positive,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr h.stronger)] at hh
  rw [axisPrice,div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr h.stronger),mul_comm]
  exact hh


end GibbsWindow

end Squeezing.GraphEnergy.Radial
