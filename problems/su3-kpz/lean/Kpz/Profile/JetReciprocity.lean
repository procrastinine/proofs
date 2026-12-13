import Kpz.Profile.JetPoisson

/-!
# Reciprocity for the strip walk

The source of the Green function is at the first height and width.
After one step the source has a density on the rapidity axis. Pairing
the incoming weight with the row at the same vertex cancels all the
convolutions except this initial term and the local harmonic defect.
-/
noncomputable section

open Real Filter Set MeasureTheory

namespace Kpz.Profile.Cut.Jet
open Scatter.Cell

variable {d : ℕ}


def initial (j : Fin 2) (x : ℝ) :=
  if j = 0 then strip x else π * Real.tanh (π*x) * strip x

lemma initial_abs (j : Fin 2) (x : ℝ) : |initial j x| ≤ π * strip x := by
  unfold initial
  split
  · rw [abs_of_pos (strip_pos _)]
    exact le_mul_of_one_le_left (strip_pos _).le (by linarith [Real.pi_gt_three])
  · rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (strip_pos _)]
    apply mul_le_mul_of_nonneg_right _ (strip_pos _).le
    apply mul_le_of_le_one_right Real.pi_pos.le
    exact (Real.abs_tanh_lt_one _).le

lemma initial_integrable (j : Fin 2) : Integrable (initial j) := by
  have hm : Measurable (initial j) := by
    unfold initial
    by_cases hj : j = 0
    · simp only [hj,ite_true]; exact strip_measurable
    · simp only [ite_eq_right hj, Real.tanh_eq_sinh_div_cosh]
      refine Measurable.mul ?_ strip_measurable
      exact measurable_const.mul (Measurable.div ((Real.continuous_sinh.comp
        (continuous_const.mul continuous_id')).measurable) ((Real.continuous_cosh.comp
        (continuous_const.mul continuous_id')).measurable))
  exact (strip_integrable.const_mul π).mono' hm.aestronglyMeasurable
    (.of_forall fun x => (Real.norm_eq_abs _).le.trans (initial_abs j x))

def KernelLaw (d : ℕ) : Prop :=
  ∀ (j : Fin 2) (a : Plane d) (n : ℕ) (u : ℝ), adjoint j a n u =
    extend (inward j a n) u + if n = 0 ∧ a.val = 0 then initial j u else 0

namespace Response

variable (p : Response d) (a : Plane d) (n : ℕ) (j : Fin 2)

lemma outward_measurable : Measurable (p.outward a n) := by
  have hp : Measurable (fun u => previous (fun m => p.p (a,m) u) n) := by
    cases n with
    | zero => exact measurable_const
    | succ m => exact p.measurable _
  exact (measurable_const.mul ((p.measurable _).add hp)).add
    (Finset.measurable_fun_sum _ fun b _ => measurable_const.mul (p.measurable _))

lemma outward_abs (u : ℝ) : |p.outward a n u| ≤ 2+d := by
  have hp : |previous (fun m => p.p (a,m) u) n| ≤ 1 := by
    cases n with
    | zero => norm_num [previous]
    | succ m => exact p.bound _ _
  unfold outward
  apply (abs_add_le _ _).trans
  apply add_le_add
  · rw [abs_mul, abs_of_pos (lateral_mem a n).1]
    apply (mul_le_of_le_one_left (abs_nonneg _) (lateral_mem a n).2).trans
    exact (abs_add_le _ _).trans (by linarith [p.bound (a,n+1) u])
  · apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine (Finset.sum_le_sum (g := fun _ => (1:ℝ)) fun b _ => ?_).trans ?_
    · rw [abs_mul, abs_of_nonneg (vertical_mem a b n).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (vertical_mem a b n).2).trans (p.bound _ _)
    · simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,mul_one]
      exact_mod_cast Nat.sub_le _ _

def defect (u : ℝ) := p.p (a,n) u - extend (p.outward a n) u

def start := ∫ u, initial j u * p.outward a n u

lemma outward_test {g : ℝ → ℝ} (hg : Integrable g) :
    Integrable (fun u => g u * p.outward a n u) :=
  integrable_weighted_at hg (g := fun _ : Unit => p.outward a n)
    (fun _ => p.outward_measurable a n) (fun _ => p.outward_abs a n) ()

lemma extend_test {g : ℝ → ℝ} (hg : Integrable g) :
    Integrable (fun u => g u * extend (p.outward a n) u) :=
  integrable_weighted_at hg (g := fun _ : Unit => extend (p.outward a n))
    (fun _ => extend_measurable (p.outward_measurable a n))
    (fun _ => extend_abs (p.outward_abs a n)) ()

theorem reciprocity_at (hk : KernelLaw d) :
    p.balance j a n = (if n = 0 ∧ a.val = 0 then p.start a n j else 0) -
      ∫ u, inward j a n u * p.defect a n u := by
  have hi := inward_integrable a j n
  have he := pairing hi (p.outward_measurable a n) (p.outward_abs a n)
  simp_rw [balance,defect,mul_sub,hk j a n]
  rw [integral_sub (integrable_weighted_at hi p.measurable p.bound (a,n))
    (p.extend_test a n hi),he]
  by_cases h : n = 0 ∧ a.val = 0
  · simp only [ite_eq_left h,add_mul]
    rw [integral_add (p.outward_test a n (extend_integrable hi))
      (p.outward_test a n (initial_integrable j)),start]
    ring
  · simp only [ite_eq_right h, add_zero]
    ring

theorem reciprocity (hd : 2 ≤ d) (hk : KernelLaw d) (t : ℝ) :
    source t n - divergence (p.flux j) n =
      source (t - p.start ⟨0,by omega⟩ 0 j) n +
      ∑ a : Plane d, ∫ u, inward j a n u * p.defect a n u := by
  let o : Plane d := ⟨0,by omega⟩
  have h (a : Plane d) : a.val = 0 ↔ a = o := ⟨fun ha => Fin.ext ha,fun ha => congrArg Fin.val ha⟩
  rw [← p.balance_sum]
  simp_rw [fun a => p.reciprocity_at a n j hk,h]
  rw [Finset.sum_sub_distrib]
  cases n <;> simp [source,o]
  ring

theorem local_bound (hd : 2 ≤ d) (hk : KernelLaw d) {t E : ℝ} (he : 0 ≤ E)
    (he' : |t - p.start ⟨0,by omega⟩ 0 j| ≤ E)
    (hf : ∀ (a : Plane d) (u : ℝ), |p.defect a n u| ≤ E*((n:ℝ)+1+|u|)^2) :
    |source t n - divergence (p.flux j) n| ≤
      (1 + d * sumBound d) * E * factor j (n+1) := by
  have hf0 : 0 ≤ factor j ((n:ℝ)+1) := factor_pos _ (by positivity)
  have hb := sumBound_nonneg d
  rw [p.reciprocity n j hd hk t]
  refine (abs_add_le _ _).trans ?_
  rw [add_mul, add_mul, one_mul]
  refine add_le_add ?_ ?_
  · cases n
    · simpa [source,factor] using he'
    · rw [source,ite_eq_right (by omega), abs_zero]; positivity
  · refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (fun a _ => against_error a j n he (hf a))).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,
      mul_assoc (d:ℝ) (sumBound d),mul_assoc (d:ℝ)]
    gcongr
    omega

end Response
end Kpz.Profile.Cut.Jet
