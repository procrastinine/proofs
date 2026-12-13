import Kpz.Profile.WaveUniformCorners
import Kpz.Profile.WaveUniformTrace

/-!
# Holomorphic data of the relative product

All products at a finite stage are on the compact space of lists
of orthogonal projections. Thus even when the two paths are coupled,
their derivatives have integrable squared norm. Measurability on the
arc follows from the scalar logarithms of the line factors.
-/

noncomputable section

open Matrix MeasureTheory Kpz.Profile.Scatter
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

variable {n : ℕ} {ι : Type}

lemma spin_continuous (s : ι → RowLabel) (i : ι) :
    Continuous (fun p : ι → Plane (Fin n) => spin s p i) := by
  unfold spin
  fun_prop

lemma current_continuous (s : ι → RowLabel) (L : List ι) :
    Continuous (fun p : ι → Plane (Fin n) => current s L p) := by
  induction L with
  | nil => exact continuous_const
  | cons i L ih => exact (spin_continuous s i).add ih

variable [Fintype ι] {s : ι → RowLabel} {R : ℝ}
  (hs : ∀ i, Small R (s i)) (L M : List ι)
  {T : (ι → Plane (Fin n)) → ι → Plane (Fin n)}

lemma patch_measurable (hc : Continuous T) (l : ι) (z : Argument R) (i j : Fin n) :
    Measurable (fun p : (ι → Plane (Fin n)) × ℝ =>
      patch (T p.1 l).val (z.value (Arc.arc p.2)) i j) := by
  have hm : Measurable (fun p : (ι → Plane (Fin n)) × ℝ => z.value (Arc.arc p.2)) :=
    z.measurable.comp ((show Continuous Arc.arc by unfold Arc.arc; fun_prop).measurable.comp
      measurable_snd)
  have he : Measurable (fun p : (ι → Plane (Fin n)) × ℝ => (T p.1 l).val i j) :=
    (((continuous_apply l).comp (hc.comp continuous_fst)).subtype_val.matrix_elem i j).measurable
  simp only [patch,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply]
  exact (Complex.continuous_exp.measurable.comp (hm.neg.div_const (n:ℂ))).mul
    (measurable_const.add (((Complex.continuous_exp.measurable.comp hm).sub_const 1).mul he))

lemma rail_measurable (i j : Fin n) :
    Measurable (fun p : (ι → Plane (Fin n)) × ℝ => rail hs L p.1 (Arc.arc p.2) i j) := by
  induction L generalizing i j with
  | nil => exact measurable_const
  | cons l L ih =>
    change Measurable (fun p : (ι → Plane (Fin n)) × ℝ =>
      (patch (p.1 l).val ((Argument.rational R (s l) (hs l)).value (Arc.arc p.2)) *
        rail hs L p.1 (Arc.arc p.2)) i j)
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun k _ =>
      (patch_measurable (n := n) (ι := ι) continuous_id l
        (Argument.rational R (s l) (hs l)) i k).mul (ih k j)

lemma back_measurable (hc : Continuous T) (i j : Fin n) :
    Measurable (fun p : (ι → Plane (Fin n)) × ℝ => back hs L (T p.1) (Arc.arc p.2) i j) := by
  induction L generalizing i j with
  | nil => exact measurable_const
  | cons l L ih =>
    simp only [back_cons,Matrix.mul_apply]
    exact Finset.measurable_sum _ fun k _ =>
      (ih i k).mul (patch_measurable hc l (Argument.rational R (s l) (hs l)).opposite k j)

lemma relative_measurable (hc : Continuous T) (i j : Fin n) :
    Measurable (fun p : (ι → Plane (Fin n)) × ℝ => relative hs L M T p.1 (Arc.arc p.2) i j) := by
  simp only [relative,Matrix.mul_apply]
  exact Finset.measurable_sum _ fun k _ =>
    (back_measurable hs M hc i k).mul (rail_measurable hs L k j)

omit [Fintype ι] in
lemma difference_continuous (s : ι → RowLabel) (hc : Continuous T) :
    Continuous (difference s L M T) :=
  (current_continuous s L).sub ((current_continuous s M).comp hc)

theorem matrix_input [NeZero n] {ν : Measure (ι → Plane (Fin n))} [IsProbabilityMeasure ν]
    (hc : Continuous T) (hm : MeasurePreserving T ν ν) (hp : ∀ᵐ p ∂ν, ∀ i, IsLine (p i)) :
    MatrixInput ν R (difference s L M T) (relative hs L M T) := by
  have hd := difference_continuous L M s hc
  refine ⟨fun i j => (hd.matrix_elem i j).measurable,relative_measurable hs L M hc,
    ?_,Coherent.integrable_cont (Complex.continuous_re.comp (hd.matrix_mul hd).matrix_trace)⟩
  filter_upwards [hp,hm.quasiMeasurePreserving.ae hp] with p h₁ h₂
  exact relative_analytic hs p (NeZero.pos n) h₁ h₂

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
