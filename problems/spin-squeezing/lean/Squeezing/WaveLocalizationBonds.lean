module

public import Squeezing.WaveLocalizationSigned

@[expose] public section

/-!
# From pair couplings to the linearized spin equations
-/

noncomputable section
namespace Squeezing.WaveLocalization
open Finset

variable {ι : Type*} [Fintype ι] [PseudoMetricSpace ι]
variable {C d s R σ δ r K : ℝ}


variable {J U : Operator ι}

/-- The row sum is the on-site coefficient in both equations. -/
def incidence (J : Operator ι) : Operator ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (fun i => (∑ j, entry J i j) * v i)
      map_add' := by
        intro v w
        apply PiLp.ext
        intro i
        change _ * (v i+w i) = _ * v i + _ * w i
        ring
      map_smul' := by
        intro a v
        apply PiLp.ext
        intro i
        change _ * (a*v i) = a * (_ * v i)
        ring }

omit [PseudoMetricSpace ι] in
theorem constant_mode (J : Operator ι) :
    (incidence J - J) (WithLp.toLp 2 (fun _ => 1)) = 0 := by
  apply PiLp.ext
  intro i
  change (∑ j, entry J i j) * 1 - J _ i = 0
  simp [apply_eq]

theorem Decay.row (g : Growth ι C d) (hj : Decay J K d σ)
    (hk : 0 ≤ K) (hs : 0 < σ) (i : ι) :
    ∑ j, |entry J i j| ≤ K*volume C d (d+σ) := by
  apply (sum_le_sum fun j _ => hj.entry_le g hk hs i j).trans
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left ((g.schur (lt_add_of_pos_right d hs)).row i) hk

def strength (C K d σ : ℝ) := K*volume C d (d+σ)+K

theorem subtraction (g : Growth ι C d) (hj : Decay J K d σ) (hu : Decay U K d σ)
    (hk : 0 ≤ K) (hs : 0 < σ) :
    Decay (incidence J - U) (strength C K d σ) d σ := by
  intro i j
  change |(∑ k, entry J i k) * unit j i - entry U i j| ≤ _
  rw [strength,add_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ (hu i j))
  classical
  by_cases h : i=j
  · subst j
    simpa [unit,PiLp.single_apply] using (abs_sum_le_sum_abs _ _).trans (hj.row g hk hs i)
  rw [show unit j i = 0 by simp [unit,h],mul_zero,abs_zero]
  exact mul_nonneg (mul_nonneg hk (volume_nonneg g.constant (lt_add_of_pos_right _ hs)))
    (by positivity)

/-- For power-law pair couplings the spatial constants are uniform in
the number of sites and independent of the spectral gap. -/
theorem bonds (g : Growth ι C d) (hj : Decay J K d σ) (hu : Decay U K d σ)
    (hC : (incidence J - U).IsPositive) (hL : (incidence J - J).IsPositive)
    (hk : 0 ≤ K) (hδ : 0 < δ) (hu' : δ ≤ 1) (hs : δ < σ) (t : ℝ) :
    DiffuseSpin.Schur (fun i j =>
      |entry (wave (Pair.generator (incidence J - U) (incidence J - J)) t) i j|)
      (prefactor (2*C) d σ δ (strength C K d σ) (Pair.speed C (strength C K d σ) d σ) *
        (1+|t|)^(1+d/δ)) := by
  have hp := hδ.trans hs
  exact Pair.localized_abs g hC hL (subtraction g hj hu hk hp) (subtraction g hj hj hk hp)
    (add_nonneg (mul_nonneg hk (volume_nonneg g.constant (lt_add_of_pos_right _ hp))) hk)
    hδ hu' hs t

end Squeezing.WaveLocalization
