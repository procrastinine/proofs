module

public import Squeezing.ProductEnergyCollective

@[expose] public section

/-!
# Comparing the easy-plane partition function with the field maximum

Both comparisons apply to every rotational K. Along each spin ladder
the K-weight is constant, so the upper bound averages shifted field
traces on a finite mesh. The lower bound needs just one field and
does not require the pressure gap.
-/

noncomputable section
namespace Squeezing.ProductEnergy.Collective

open ChainOperators HybridCasimir HybridGibbs Conjecture Mixed Ward
open Velocity GibbsSymmetry GraphCost TowerIdentity QuarticThermal.Distance

variable {N : ℕ} {K : Op N} {β J a m c A : ℝ}

theorem mesh_maximum (hN : 0 < N) (h : Gap K β J m A c) :
    ∑ j : Fin (steps N), Real.exp (pressure K β J (mesh N j)) ≤
      Real.exp (pressure K β J m + A) * (8*(1+4/c)) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (mesh_gaussian hN m h.curvature) (Real.exp_pos _).le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [←Real.exp_add,Real.exp_le_exp]
  obtain ⟨hl,hr⟩ := mesh_bounds N j
  linarith only [h.bound (mesh N j) ⟨hl,hr.le⟩]

theorem mesh_sum (s : Spectrum K) (β J : ℝ) :
    ∑ i, bare s β i * envelope N (β*J/2) (s.m i) =
      Real.exp (3*(β*J/2)/2) * ∑ j : Fin (steps N), Real.exp (pressure K β J (mesh N j)) := by
  unfold envelope
  simp_rw [mul_left_comm (bare s β _) (Real.exp _),←Finset.mul_sum]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => field_sum s β J _

theorem upper_raw (s : Spectrum K) (hN : 0 < N) (h : Gap K β J m A c) (hv : 0 < β*a/2) :
    Real.exp (logZ (magnet K J a) β) ≤
      Real.exp (pressure K β J m + A)*(steps N:ℝ)*upperFactor (β*J/2) (β*a/2) c := by
  rw [←magnet_sum s]
  have hb := gaussian_ladder s.d hN hv (tilted s β J)
    (fun i => bare s β i * envelope N (β*J/2) (s.m i))
    (fun i => by unfold tilted bare; positivity)
    (fun i => by unfold bare envelope; positivity) (fixed_weight s β J)
    (fun i hi => by
      obtain ⟨hl,he⟩ := highest s i hi
      rw [tilted,he]
      exact mul_le_mul_of_nonneg_left (envelope_bound hN h.scale hl
        ((le_abs_self _).trans (s.charge_cap i))) (Real.exp_pos _).le)
  rw [mesh_sum] at hb
  apply hb.trans
  rw [axialBound,upperFactor]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mesh_maximum hN h) (Real.exp_pos _).le)
    (by positivity))
  exact le_of_eq (by ring)

theorem upper (hN : 0 < N) (hk : Rotational K) (h : Gap K β J m A c) (hv : 0 < β*a/2) :
    logZ (magnet K J a) β ≤ pressure K β J m + A + Real.log (steps N) +
      Real.log (upperFactor (β*J/2) (β*a/2) c) := by
  have hs := steps_pos N
  have hc := h.curvature
  have hh := Real.log_le_log (Real.exp_pos _) (upper_raw (levels hk) hN h hv)
  rwa [Real.log_exp,Real.log_mul (by positivity) (by unfold upperFactor; positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_exp] at hh

theorem span_trace (s : Spectrum K) (hN : 0 < N) (hv : 0 ≤ β*a/2) (J : ℝ) :
    ∑ i, (if s.r i = 0 then tilted s β J i*span N (s.m i+1) else 0) ≤
      Real.exp (4*(β*a/2)) * Real.exp (logZ (magnet K J a) β) := by
  rw [ladder_span s.d N _ (fixed_weight s β J),←magnet_sum s,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm (Real.exp (4*(β*a/2)))]
  exact mul_le_mul_of_nonneg_left (span_step hN hv _) (by unfold tilted bare; positivity)

theorem lower_raw (s : Spectrum K) (hN : 0 < N) (hu : 0 < β*J/2) (hm : 0 < m)
    (hv : 0 ≤ β*a/2) :
    Real.exp (pressure K β J m)*(steps N:ℝ) ≤
      Real.exp (logZ (magnet K J a) β) * lowerFactor (β*J/2) (β*a/2) m := by
  let u := β*J/2
  let w := fun i => steps N * bare s β i * Real.exp (-(u*N*m^2))
  let g := fun i => if s.r i = 0 then tilted s β J i * span N (s.m i+1) else 0
  have hw (i) : 0 ≤ w i := by unfold w bare; positivity
  have hg (i) : 0 ≤ g i := by
    unfold g span
    split
    · exact mul_nonneg (by unfold tilted bare; positivity)
        (le_min (le_max_right _ _) (steps_pos _).le)
    exact le_rfl
  have hh := geometric s (u:=2*(u*m)) w (fun i => shortFactor u m*g i) hw
    (fun i => mul_nonneg (by unfold shortFactor; positivity) (hg i))
    (fun i j h => by unfold w bare; rw [fixed s i j h])
    (fun i hi => by
      obtain ⟨hl,he⟩ := highest s i hi
      have ht := mul_le_mul_of_nonneg_left (top_lower hN hu hm hl) (Real.exp_pos (-β*s.b i)).le
      simp only [g,hi,↓reduceIte,tilted,he,w,bare,u]
      rw [sub_eq_add_neg,Real.exp_add] at ht
      linarith only [ht])
  have hf : ∑ i, w i * Real.exp (2*(u*m)*s.m i) =
      Real.exp (pressure K β J m)*(steps N:ℝ) := by
    rw [←field_sum s,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.exp_add]
    unfold w u
    ring
  rw [hf,←Finset.mul_sum] at hh
  have h := hh.trans (mul_le_mul_of_nonneg_left (span_trace s hN hv J)
    (by unfold shortFactor; positivity))
  rw [lowerFactor,←mul_div_assoc,le_div_iff₀ (decay hu hm)]
  unfold u at h
  linarith only [h]

theorem lower (hN : 0 < N) (hk : Rotational K) (hu : 0 < β*J/2) (hm : 0 < m)
    (hv : 0 ≤ β*a/2) :
    pressure K β J m + Real.log (steps N) ≤ logZ (magnet K J a) β +
      Real.log (lowerFactor (β*J/2) (β*a/2) m) := by
  have hs := steps_pos N
  have hh := Real.log_le_log (by positivity) (lower_raw (levels hk) hN hu hm hv)
  rwa [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (lowerFactor_pos hu _ hm).ne',Real.log_exp,Real.log_exp] at hh

end Squeezing.ProductEnergy.Collective
