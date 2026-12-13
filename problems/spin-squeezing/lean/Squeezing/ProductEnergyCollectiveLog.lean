module

public import Squeezing.ProductEnergyCollectiveOrbit

@[expose] public section

/-!
# The logarithmic comparison from an ordinary field-pressure gap

No multiplicities or product structure are required in this criterion.
Once the field pressure of a rotational interaction has the prescribed
quadratic gap, the selected state admits a finite mixture agreeing on
neutral observables whose logarithm differs from the easy-plane Gibbs
logarithm by a bounded root mean square.
-/

noncomputable section
namespace Squeezing.ProductEnergy.Collective

open ChainOperators HybridCasimir HybridGibbs Conjecture Mixed MixedNoise Ward
open Velocity GibbsSymmetry GraphCost TowerIdentity

variable {N : ℕ} {K ρ L H : Op N} {β J a u v m A c R C : ℝ}

def angularBound (m R : ℝ) := (1+16*R/m^2)*8

theorem angular_bound (hN : 0 < N) (hm : 0 < m) (d : Frame ρ L)
    (hf : rms ρ (fluctuationOp N m) ≤ R*N) (j : Fin (steps N)) :
    ∑ i, mean (half (evolve (U N (angle N i)) L)) (half (evolve (U N (angle N j)) L)) ≤
      angularBound m R := by
  have hn : 0 < (N:ℝ) := by positivity
  have hr := nonneg_of_mul_nonneg_left (Ward.prepared_nonneg.trans hf) hn
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (sum_ramp (steps N) (j.val:ℝ) (by norm_num : (0:ℝ)<1) le_rfl)
    (show 0 ≤ 1+16*R/m^2 by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  let g := mean (half (evolve (U N (angle N i)) L)) (half (evolve (U N (angle N j)) L))
  have hg : g ≤ 1 := (hs_real _ _).trans_eq (by
    rw [(d.transport (unitary_U _ _)).hs_half,(d.transport (unitary_U _ _)).hs_half,mul_one])
  have he := (orbit_pair d m (angle N i) (angle N j)).trans
    (mul_le_mul_of_nonneg_left hf (by norm_num))
  rw [angle_sin,angle_sin,mesh,mesh] at he
  have hs := steps_pos N
  have hh : (i.val-j.val:ℝ)^2 * g ≤ 16*R/m^2 := by
    rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn)
    have h₁ := mul_le_mul_of_nonneg_right he (sq_nonneg (steps N:ℝ))
    have h₂ := mul_le_mul_of_nonneg_left (steps_upper hN) (show 0 ≤ 4*(R*N) by positivity)
    refine le_trans ?_ ((h₁.trans h₂).trans ?_)
    · unfold g
      exact le_of_eq (by field_simp; ring)
    exact le_of_eq (by ring)
  rw [mul_one,mul_one_div,le_div_iff₀ (by positivity)]
  change g * _ ≤ _
  linarith only [hh,hg]

def mix (ρ : Op N) := orbit (jz N) ρ (angle N)

theorem mix_agree (ρ : Op N) : Agree (jz N) ρ (mix ρ) :=
  orbit_agree (axial_symmetric _) _ _ (by rw [Fintype.card_fin]; exact steps_pos N)

theorem mix_log (hN : 0 < N) (hm : 0 < m) (d : Frame ρ L)
    (hf : rms ρ (fluctuationOp N m) ≤ R*N) (ha : Commute (jz N) H)
    (hc : rms ρ (L-H-(Real.log (steps N):ℂ) • (1:Op N)) ≤ C) :
    ∃ B, Nonempty (Frame (mix ρ) B) ∧ D₂ (mix ρ) B H ≤ orbitBound (angularBound m R) C := by
  refine orbit_log (axial_symmetric N) d (angle N)
    (by rw [Fintype.card_fin]; exact steps_pos N) ha (angular_bound hN hm d hf) ?_
  rw [Fintype.card_fin]
  exact hc

def correction (K : Op N) (β J a m : ℝ) :=
  logZ (magnet K J a) β - pressure K β J m - Real.log (steps N)

theorem log_identity (hN : 0 < N) (hk : Rotational K) (β J a m : ℝ) :
    gibbsLog (selected K J m) β - gibbsLog (magnet K J a) β -
      (Real.log (steps N):ℂ) • (1:Op N) =
    ((β*a/2/N:ℝ):ℂ) • jz N^2 - ((β*J/2/N:ℝ):ℂ) • fluctuationOp N m +
      (correction K β J a m:ℂ) • (1:Op N) := by
  rw [gibbsLog,gibbsLog,selected_log hk,correction,pressure,magnet,smul_add,
    scaled_reference,complete_square hN,selected]
  push_cast
  module

def correctionBound (u v m A c : ℝ) :=
  max (Real.log (lowerFactor u v m)) (A + Real.log (upperFactor u v c))

theorem correction_bound (hN : 0 < N) (hk : Rotational K) (h : Gap K β J m A c)
    (hv : 0 < β*a/2) :
    |correction K β J a m| ≤ correctionBound (β*J/2) (β*a/2) m A c := by
  rw [correction,correctionBound,abs_le]
  have hL := le_max_left (Real.log (lowerFactor (β*J/2) (β*a/2) m))
    (A+Real.log (upperFactor (β*J/2) (β*a/2) c))
  have hR := le_max_right (Real.log (lowerFactor (β*J/2) (β*a/2) m))
    (A+Real.log (upperFactor (β*J/2) (β*a/2) c))
  exact ⟨by linarith only [lower hN hk h.scale h.radius hv.le,hL],
    by linarith only [upper hN hk h hv,hR]⟩

def orientedBound (u v m A c : ℝ) :=
  v*(radialBound u m A+1) + u*radialBound u m A + correctionBound u v m A c

theorem oriented_log (hN : 0 < N) (hk : Rotational K) (h : Gap K β J m A c)
    (hv : 0 < β*a/2) :
    rms (initial K β J m)
      (gibbsLog (selected K J m) β - gibbsLog (magnet K J a) β -
        (Real.log (steps N):ℂ) • (1:Op N)) ≤ orientedBound (β*J/2) (β*a/2) m A c := by
  have d := initial_density hk β J m
  have hu := h.scale
  rw [log_identity hN hk,orientedBound]
  apply (prepared_add d.positive).trans
  refine add_le_add ((prepared_sub d.positive).trans ?_) ?_
  · rw [prepared_smul d.positive,prepared_smul d.positive,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity),abs_of_pos (by positivity)]
    apply le_trans (add_le_add
      (mul_le_mul_of_nonneg_left (charge_rms hN hk h.peak) (by positivity))
      (mul_le_mul_of_nonneg_left (radial_rms hN hk h.peak) (by positivity)))
    exact le_of_eq (by field_simp)
  rw [prepared_smul d.positive,prepared_one d.trace,Complex.norm_real,Real.norm_eq_abs,mul_one]
  exact correction_bound hN hk h hv

def logBound (u v m A c : ℝ) :=
  orbitBound (angularBound m (radialBound u m A)) (orientedBound u v m A c)

theorem log_comparison (hN : 0 < N) (hk : Rotational K) (h : Gap K β J m A c)
    (hv : 0 < β*a/2) :
    ∃ B, Nonempty (Frame (mix (initial K β J m)) B) ∧
      D₂ (mix (initial K β J m)) B (gibbsLog (magnet K J a) β) ≤
        logBound (β*J/2) (β*a/2) m A c := by
  refine mix_log hN h.radius (frame (levels hk) hk β J m) (radial_rms hN hk h.peak)
    ?_ (oriented_log hN hk h hv)
  exact ((HybridQuench.commute_scalar (magnet_charge hk J a) _).sub_left
    (HybridQuench.commute_scalar (Commute.one_left _) _)).symm

end Squeezing.ProductEnergy.Collective
