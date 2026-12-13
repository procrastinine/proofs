module

public import Squeezing.DiffuseMatching
public import Squeezing.DiffuseCritical

@[expose] public section

/-!
# A thermal threshold for exact energy matching, including approach to criticality
-/

noncomputable section
namespace Squeezing.DiffuseSpin
open Filter ChainOperators Exchange Mixed
open scoped Topology InnerProductSpace

variable {N : ℕ} {p : ℝ}

open GraphEnergy SpinTraces HybridCasimir OAT TowerIdentity Velocity GuardHilbert Conjecture
open Ward hiding ad
variable {H A : Op N} {k : ℕ} {J R t : ℝ}
open MixedNoise GraphEnergy.Thermal
variable {B : Op N}
variable {n : ℕ → ℕ} {ρ : ∀ i, Op (n i)} {r s e : ℕ → ℝ}
open GraphDynamics GraphEnergy.MeanField
variable {P : ∀ i, Mat (n i)} {c Jz β : ℝ}
open Layer.Thermal
open Velocity.Pointer hiding slope
variable {u v x b : ℝ} {T : Mat N}
variable {B m a : ℝ}
open HybridGibbs

theorem sample_precision (g : Diffuse P c) (J Jz D : ℝ) :
    Tendsto (fun i => sampleTime (P i) J Jz * (D * Real.sqrt (width (P i)))) atTop (𝓝 0) := by
  have hh := ((tendsto_log_mul_rpow_nhdsGT_zero
    (show (0:ℝ) < 1/2 by norm_num)).comp (width_limit g)).const_mul
    (-D/exponent 2 (2*|J|) |J-Jz|)
  rw [mul_zero] at hh
  exact hh.congr fun i => by
    rw [Function.comp_apply,←Real.sqrt_eq_rpow,sampleTime,duration,Real.log_inv]
    ring

def excess (J β : ℝ) := max 0 (β*J/2 - 2)

theorem level_size (ht : Regular T 0) (hn : 0 < N) (hw : width T ≤ 1)
    (hz : 0 ≤ Jz) (hj : Jz < J) (hl : Real.sqrt (width T) ≤ β*J/2) (hb : β*J/2+1 ≤ B)
    (h : Exact T J Jz β p) :
    p^2 ≤ 4*excess J β + matchingCost B * Real.sqrt (width T) ∧
    4 * excess J β ≤ B^3 * (p^2 + matchingCost B * Real.sqrt (width T)) := by
  have hv := lt_of_lt_of_le (Real.sqrt_pos.mpr (width_pos ht hn)) hl
  obtain ⟨m,hm⟩ := phase_exists hv
  have hB : 0 < B := by linarith only [hb,hv]
  have hs := phase_size hm (B:=B) (by linarith only [hb])
  have hx := abs_le.mp (product_control ht hn hw hz hj hm hl hb h)
  unfold excess
  constructor
  · linarith only [hs.1,hx.2]
  linarith only [hs.2,mul_le_mul_of_nonneg_left hx.1 (pow_pos hB 3).le]

variable {t γ : ℕ → ℝ}

theorem energy_window (g : Diffuse P c) (hz : 0 ≤ Jz) (hj : Jz < J)
    (hβ : 0 < β) (hγ : Tendsto γ atTop (𝓝 β))
    (he : ∀ᶠ i in atTop, Exact (P i) J Jz (γ i) (r i))
    (ht : ∀ᶠ i in atTop, t i ∈ Set.Icc 0 (sampleTime (P i) J Jz)) :
    Tendsto (fun i => t i * r i^2) atTop atTop ↔
    Tendsto (fun i => t i * excess J (γ i)) atTop atTop := by
  let B := β*J/2+2
  have hJ := hz.trans_lt hj
  have hp := half_pos (mul_pos hβ hJ)
  have hB : 0 < B := by unfold B;positivity
  have hv := (tendsto_nhdsWithin_iff.mp (width_limit g)).1
  have hx := (hγ.mul_const J).div_const 2
  have hm := (sample_precision g J Jz (matchingCost B)).eventually_le_const zero_lt_one
  have hh : ∀ᶠ i in atTop, t i * r i^2 ≤ 4*(t i*excess J (γ i))+1 ∧
      4*(t i*excess J (γ i)) ≤ B^3 * (t i * r i^2+1) := by
    have hl := hx.eventually_const_lt (half_lt_self hp)
    have hu := hx.eventually_le_const (show β*J/2 < B-1 by unfold B;linarith)
    have hh' := hv.sqrt
    rw [Real.sqrt_zero] at hh'
    filter_upwards [g.regular,g.growing.eventually (eventually_gt_atTop 0),
      hv.eventually_le_const zero_lt_one,hh'.eventually_le_const (half_pos hp),
      hl,hu,he,ht,hm] with i hi hn hw hw' hli hui hei hti hmi
    have hs := level_size hi hn hw hz hj (hw'.trans hli.le) (B:=B)
      (by linarith only [hui]) hei
    have hc : 0 ≤ matchingCost B := by
      unfold matchingCost volumeCost tiltCost
      positivity
    have hf := (mul_le_mul_of_nonneg_right hti.2
      (mul_nonneg hc (Real.sqrt_nonneg _))).trans hmi
    constructor
    · linarith only [hf,mul_le_mul_of_nonneg_left hs.1 hti.1]
    linarith only [mul_le_mul_of_nonneg_left hf (pow_pos hB 3).le,
      mul_le_mul_of_nonneg_left hs.2 hti.1]
  constructor
  · intro h
    apply tendsto_atTop.mpr
    intro L
    filter_upwards [hh,h.eventually (eventually_ge_atTop (4*L+1))] with i hi hi'
    linarith only [hi.1,hi']
  intro h
  apply tendsto_atTop.mpr
  intro L
  filter_upwards [hh,h.eventually (eventually_ge_atTop (B^3*(L+1)/4))] with i hi hi'
  apply le_of_mul_le_mul_left _ (pow_pos hB 3)
  linarith only [hi.2,hi']

theorem exact_window_iff (g : Diffuse P c) (hz : 0 ≤ Jz) (hj : Jz < J)
    (hβ : 0 < β) (hγ : Tendsto γ atTop (𝓝 β))
    (he : ∀ᶠ i in atTop, Exact (P i) J Jz (γ i) (r i))
    (hl : ∀ᶠ i in atTop, 0 ≤ r i) (hu : ∀ᶠ i in atTop, r i ≤ 1)
    (ht : ∀ᶠ i in atTop, t i ∈ Set.Icc 0 (sampleTime (P i) J Jz)) :
    Vanishing (fun i => output (xxz 0 J Jz (P i)) (r i) (t i)) ↔
      Tendsto (fun i => t i * excess J (γ i)) atTop atTop :=
  (window_iff g hj.ne hl hu ht).trans (energy_window g hz hj hβ hγ he ht)

end Squeezing.DiffuseSpin
