module

public import Kpz.Profile.WaveUniformFiniteSite

/-!
# The energy of a finite random product

At zero the mixed terms of the derivative are centred pairwise
overlaps of the incoming lines. The overlaps are bounded by one,
so the trace formula requires neither independence nor a moment
assumption on the full matrix product.
-/

@[expose] public section

noncomputable section

open Matrix Real MeasureTheory Set

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} {n m : ℕ} {R : ℝ}

structure Lines (ν : Measure Ξ) (n m : ℕ) where
  ray : Ξ → Fin m → Ray n
  measurable : ∀ l i j, Measurable (fun ξ => ray ξ l i j)
  unit : ∀ᵐ ξ ∂ν, ∀ l, (ray ξ l)ᴴ * ray ξ l = 1

namespace Lines

variable (v : Lines ν n m) (z : Fin m → Argument R)

lemma projection_measurable (l : Fin m) (i j : Fin n) :
    Measurable (fun ξ => (v.ray ξ l * (v.ray ξ l)ᴴ) i j) := by
  simp only [Matrix.mul_apply,conjTranspose_apply]
  exact Finset.measurable_sum _ fun k _ =>
    (v.measurable l i k).mul (continuous_star.measurable.comp (v.measurable l j k))

lemma source_measurable (i j : Fin n) :
    Measurable (fun ξ => source z (v.ray ξ) i j) := by
  simp only [source,Matrix.sum_apply,generator,centered,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply]
  exact Finset.measurable_sum _ fun l _ =>
    measurable_const.mul ((v.projection_measurable l i j).sub measurable_const)

lemma site_measurable (l : Fin m) (i j : Fin n) :
    Measurable (fun p : Ξ × ℝ => site (v.ray p.1 l) ((z l).value (Arc.arc p.2)) i j) := by
  have hm : Measurable (fun p : Ξ × ℝ => (z l).value (Arc.arc p.2)) :=
    (z l).measurable.comp ((show Continuous Arc.arc by unfold Arc.arc; fun_prop).measurable.comp
      measurable_snd)
  have he : Measurable (fun p : Ξ × ℝ => (v.ray p.1 l * (v.ray p.1 l)ᴴ) i j) :=
    (v.projection_measurable l i j).comp measurable_fst
  simp only [site,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply]
  exact (Complex.continuous_exp.measurable.comp (hm.neg.div_const (n:ℂ))).mul
    (measurable_const.add (((Complex.continuous_exp.measurable.comp hm).sub_const 1).mul he))

lemma row_measurable (i j : Fin n) :
    Measurable (fun p : Ξ × ℝ => row z (v.ray p.1) (Arc.arc p.2) i j) := by
  induction m generalizing i j with
  | zero =>
    simp only [row,List.ofFn_zero,List.prod_nil]
    exact measurable_const
  | succ m ih =>
    let u : Lines ν n m :=
      ⟨fun ξ l => v.ray ξ l.succ,fun l => v.measurable l.succ,
        v.unit.mono fun _ h l => h l.succ⟩
    simp only [row,List.ofFn_succ,List.prod_cons,Matrix.mul_apply]
    exact Finset.measurable_sum _ fun k _ =>
      (v.site_measurable z 0 i k).mul (ih u (fun l => z l.succ) k j)

lemma mass_measurable (i j : Fin m) :
    Measurable (fun ξ => mass (v.ray ξ i) (v.ray ξ j)) := by
  simp only [mass,Matrix.mul_apply,conjTranspose_apply]
  exact Finset.measurable_sum _ fun l _ => Measurable.pow_const
    (Measurable.norm (Finset.measurable_sum _ fun k _ =>
      (continuous_star.measurable.comp (v.measurable j k l)).mul (v.measurable i k 0))) _

variable [IsProbabilityMeasure ν]

lemma mass_integrable (i j : Fin m) :
    Integrable (fun ξ => mass (v.ray ξ i) (v.ray ξ j)) ν := by
  refine (integrable_const (1:ℝ)).mono' (v.mass_measurable i j).aestronglyMeasurable ?_
  filter_upwards [v.unit] with ξ hξ
  rw [Real.norm_of_nonneg (mass_nonneg _ _)]
  exact mass_le (hξ i) (hξ j)

private lemma term (i j : Fin m) :
    Integrable (fun ξ => (z i).slope * (z j).slope *
      (mass (v.ray ξ i) (v.ray ξ j) - (n:ℝ)⁻¹)) ν :=
  ((v.mass_integrable i j).sub (integrable_const _)).const_mul _

def covariance : ℝ :=
  ∑ i, ∑ j, (z i).slope * (z j).slope *
    ((∫ ξ, mass (v.ray ξ i) (v.ray ξ j) ∂ν) - (n:ℝ)⁻¹)

lemma source_integrable (hn : 0 < n) :
    Integrable (fun ξ => (trace (source z (v.ray ξ) * source z (v.ray ξ))).re) ν := by
  refine (integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ =>
    v.term z i j).congr ?_
  exact v.unit.mono fun ξ hξ => (source_square hn z hξ).symm

theorem trace_identity (hn : 0 < n) :
    (∫ ξ, (trace (source z (v.ray ξ) * source z (v.ray ξ))).re ∂ν) = v.covariance z := by
  rw [integral_congr_ae (v.unit.mono fun ξ hξ => source_square hn z hξ),covariance]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum Finset.univ (fun j _ => v.term z i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => v.term z i j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul,integral_sub (v.mass_integrable i j) (integrable_const _),
    integral_const,probReal_univ,one_smul]

end Lines

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
