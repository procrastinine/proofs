module

public import Mbl.Sun.Mean

/-!
# Measurability of the worst loss of memory

The field-dependent upper bound concerns all real times at once.
The supremum is measurable even if diagonalizing the matrix would
require discontinuous choices of an eigenbasis.
-/

@[expose] public section

noncomputable section

namespace Mbl.Sun

open Matrix Complex MeasureTheory Mbl.Memory
open scoped Matrix.Norms.L2Operator

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι]

/-- Maximal loss of spin autocorrelation at any real time. -/
def worst (H Z : Matrix ι ι ℂ) : ℝ := ⨆ t : ℝ, 1 - corr H Z t

theorem corr_continuous (Z : Matrix ι ι ℂ) (t : ℝ) :
    Continuous (fun H : Matrix ι ι ℂ => corr H Z t) := by
  have he : Continuous (fun H : Matrix ι ι ℂ => propagator H t) := by
    let : NormedAlgebra ℚ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
    have hc : Continuous (fun H : Matrix ι ι ℂ => t • (Complex.I • H)) := by fun_prop
    exact NormedSpace.exp_continuous.comp hc
  exact (Complex.continuous_re.comp
    (((he.mul continuous_const).mul he.star).mul continuous_const).matrix_trace).div_const _

variable {H Z : Matrix ι ι ℂ} [Nonempty ι]

theorem deficit_mem (hH : H.IsHermitian) (hZ : Z.IsHermitian) (hZZ : Z * Z = 1)
    (t : ℝ) : 1 - corr H Z t ∈ Set.Icc (0 : ℝ) 2 := by
  rw [corr_deficit_eq hH hZ hZZ]
  refine ⟨div_nonneg (hsSq_nonneg _) (by norm_num), ?_⟩
  have h := hsSq_sub_le (orbit H Z t) Z
  rw [hsSq_orbit hH, hsSq_sign hZ hZZ] at h
  linarith

theorem deficit_le_worst (hH : H.IsHermitian) (hZ : Z.IsHermitian) (hZZ : Z * Z = 1)
    (t : ℝ) : 1 - corr H Z t ≤ worst H Z :=
  le_ciSup (show BddAbove (Set.range fun s => 1 - corr H Z s) from
    ⟨2, by rintro _ ⟨s,rfl⟩; exact (deficit_mem hH hZ hZZ s).2⟩) t

theorem worst_mem (hH : H.IsHermitian) (hZ : Z.IsHermitian) (hZZ : Z * Z = 1) :
    worst H Z ∈ Set.Icc (0 : ℝ) 2 :=
  ⟨(deficit_mem hH hZ hZZ 0).1.trans (deficit_le_worst hH hZ hZZ 0),
    ciSup_le fun t => (deficit_mem hH hZ hZZ t).2⟩

theorem Prepared.worst_le {w c a : ℝ} (hp : Prepared H Z w c a)
    (hH : H.IsHermitian) (hZ : Z.IsHermitian) (hZZ : Z * Z = 1) :
    worst H Z ≤ 2 * (c * a) := ciSup_le (hp.memory hH hZ hZZ).1

variable [MeasurableSpace Ω] {K : Ω → Matrix ι ι ℂ}

theorem worst_measurable (hm : StronglyMeasurable K) (hK : ∀ x, (K x).IsHermitian)
    (hZ : Z.IsHermitian) (hZZ : Z * Z = 1) : Measurable (fun x => worst (K x) Z) := by
  let : MeasurableSpace (Matrix ι ι ℂ) := borel _
  let : BorelSpace (Matrix ι ι ℂ) := ⟨rfl⟩
  let g (t : ℝ) (A : Matrix ι ι ℂ) := min 2 (1 - corr A Z t)
  have hb (A : Matrix ι ι ℂ) : BddAbove (Set.range fun t => g t A) := by
    exact ⟨2, by rintro _ ⟨t,rfl⟩; exact min_le_left _ _⟩
  have hc : LowerSemicontinuous (fun A => ⨆ t, g t A) :=
    lowerSemicontinuous_ciSup hb fun t =>
      (continuous_const.min (continuous_const.sub (corr_continuous Z t))).lowerSemicontinuous
  have he : (fun x => worst (K x) Z) = (fun A => ⨆ t, g t A) ∘ K := by
    funext x
    simp only [Function.comp_apply, worst, g, min_eq_right (deficit_mem (hK x) hZ hZZ _).2]
  rw [he]
  exact hc.measurable.comp hm.measurable

theorem worst_integrable (hm : StronglyMeasurable K) (hK : ∀ x, (K x).IsHermitian)
    (hZ : Z.IsHermitian) (hZZ : Z * Z = 1) (μ : Measure Ω) [IsFiniteMeasure μ] :
    Integrable (fun x => worst (K x) Z) μ := by
  refine (integrable_const (2 : ℝ)).mono' (worst_measurable hm hK hZ hZZ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  have h := worst_mem (hK x) hZ hZZ
  exact (Real.norm_of_nonneg h.1).trans_le h.2

end Mbl.Sun
