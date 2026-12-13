import Kpz.Profile.LimitPoisson

/-!
# Exceptional labels and pairs in a Poisson list

The probability of at least one exceptional mark or ordered pair is
controlled by the intensity and its square. These are the exact first
two factorial moments of the count, so the estimate remains useful for
arbitrarily small intensities.
-/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal
namespace Kpz.Profile

variable {X : Type*} [MeasurableSpace X]

private lemma poisson_first_sum (r : ℝ≥0) :
    HasSum (fun n : ℕ => exp (-(r:ℝ)) * (r:ℝ)^n / n.factorial * n) (r:ℝ) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one,Nat.cast_zero,mul_zero,sub_zero]
  have ht := (hasSum_one_poissonMeasure r).mul_right (r:ℝ)
  rw [one_mul] at ht
  refine ht.congr_fun fun n => ?_
  rw [Nat.factorial_succ, pow_succ, Nat.cast_mul]
  have : 0 < ((n+1:ℕ):ℝ) := by positivity
  field_simp

private lemma poisson_pair_sum (r : ℝ≥0) :
    HasSum (fun n : ℕ => exp (-(r:ℝ)) * (r:ℝ)^n / n.factorial * (↑(n*n-n:ℕ):ℝ))
      ((r:ℝ)^2) := by
  rw [← hasSum_nat_add_iff' 2]
  norm_num [Finset.sum_range_succ]
  have ht := (hasSum_one_poissonMeasure r).mul_right ((r:ℝ)^2)
  rw [one_mul] at ht
  refine ht.congr_fun fun n => ?_
  have he : ((n:ℝ)+2)*(n+2)-(n+2) = (n+2)*(n+1) := by ring
  rw [he, Nat.factorial_succ, Nat.factorial_succ, pow_add]
  push_cast
  field_simp
  ring

/-- A list is excluded if it meets the forbidden region or contains
an ordered pair of distinct indices with forbidden marks. -/
def excluded (U : Set X) (V : Set (X × X)) : Set (Sample X) :=
  {s | (∃ i < s.1, s.2 i ∈ U) ∨
    (∃ i < s.1, ∃ j < s.1, i ≠ j ∧ (s.2 i, s.2 j) ∈ V)}

private def excludedAt (U : Set X) (V : Set (X × X)) (n : ℕ) : Set (ℕ → X) :=
  (⋃ i ∈ Finset.range n, {x | x i ∈ U}) ∪
    (⋃ p ∈ (Finset.range n).offDiag, {x | (x p.1, x p.2) ∈ V})

omit [MeasurableSpace X] in
private lemma excluded_iff {U : Set X} {V : Set (X × X)} {n : ℕ} {x : ℕ → X} :
    (n,x) ∈ excluded U V ↔ x ∈ excludedAt U V n := by
  simp only [excluded,excludedAt,mem_ofPred_eq,mem_union,mem_iUnion,Finset.mem_range,
    Finset.mem_offDiag,Prod.exists]
  aesop

private theorem measurable_excludedAt {U : Set X} {V : Set (X × X)}
    (hU : MeasurableSet U) (hV : MeasurableSet V) (n : ℕ) :
    MeasurableSet (excludedAt U V n) := by
  unfold excludedAt
  refine MeasurableSet.union ?_ ?_
  · exact .biUnion (Finset.range n).countable_toSet fun i _ => (measurable_pi_apply i) hU
  · exact .biUnion (Finset.range n).offDiag.countable_toSet fun p _ =>
      ((measurable_pi_apply p.1).prodMk (measurable_pi_apply p.2)) hV

theorem measurable_excluded {U : Set X} {V : Set (X × X)}
    (hU : MeasurableSet U) (hV : MeasurableSet V) : MeasurableSet (excluded U V) := by
  have he : excluded U V = ⋃ n : ℕ, {n} ×ˢ excludedAt U V n := by
    ext ⟨n,x⟩
    simp [excluded_iff]
  rw [he]
  exact MeasurableSet.iUnion fun n => (measurableSet_singleton n).prod (measurable_excludedAt hU hV n)

private lemma excludedAt_bound (ν : Measure X) [IsProbabilityMeasure ν] {U : Set X}
    {V : Set (X × X)} (hU : MeasurableSet U) (hV : MeasurableSet V) (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => ν)).real (excludedAt U V n) ≤
      n * ν.real U + (↑(n*n-n:ℕ):ℝ) * (ν.prod ν).real V := by
  let μ := Measure.infinitePi (fun _ : ℕ => ν)
  have hu (i : ℕ) : μ.real {x | x i ∈ U} = ν.real U := by
    unfold Measure.real
    change (μ ((fun x : ℕ → X => x i) ⁻¹' U)).toReal = _
    rw [← Measure.map_apply (μ := μ) (f := fun x : ℕ → X => x i) (measurable_pi_apply i) hU,
      show μ = Measure.infinitePi (fun _ : ℕ => ν) by rfl,
      Measure.infinitePi_map_eval (fun _ : ℕ => ν)]
  have hv (p : ℕ × ℕ) (hp : p ∈ (Finset.range n).offDiag) :
      μ.real {x | (x p.1, x p.2) ∈ V} = (ν.prod ν).real V := by
    have hind : iIndepFun (fun (i : ℕ) (x : ℕ → X) => x i) μ :=
      iIndepFun_infinitePi (X := fun _ : ℕ => @id X) (P := fun _ : ℕ => ν)
        (fun _ => measurable_id)
    have hpair := (hind.indepFun (Finset.mem_offDiag.mp hp).2.2).map_prod_eq_prod_map_map
      (measurable_pi_apply _).aemeasurable (measurable_pi_apply _).aemeasurable
    unfold μ at hpair
    rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval] at hpair
    unfold Measure.real μ
    rw [← hpair, Measure.map_apply
      ((measurable_pi_apply p.1).prodMk (measurable_pi_apply p.2)) hV]
    rfl
  unfold excludedAt
  refine (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
  · refine (measureReal_biUnion_finset_le (μ := μ) _ _).trans ?_
    rw [Finset.sum_congr rfl (fun i _ => hu i), Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
  · refine (measureReal_biUnion_finset_le (μ := μ) _ _).trans ?_
    rw [Finset.sum_congr rfl hv,Finset.sum_const,Finset.offDiag_card, Finset.card_range,
      nsmul_eq_mul]

/-- A first-moment union bound for single indices and distinct ordered
pairs, averaged over the count with no additive error in the intensity. -/
theorem sample_excluded (r : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν] {U : Set X}
    {V : Set (X × X)} (hU : MeasurableSet U) (hV : MeasurableSet V) :
    (sampleLaw r ν).real (excluded U V) ≤ (r:ℝ)*ν.real U + (r:ℝ)^2*(ν.prod ν).real V := by
  let μ := Measure.infinitePi (fun _ : ℕ => ν)
  let F := (excluded U V).indicator (fun _ => (1:ℝ))
  have hi : Integrable F (sampleLaw r ν) :=
    (integrable_const _).indicator (measurable_excluded hU hV)
  have he (n : ℕ) : (∫ x, F (n,x) ∂μ) = μ.real (excludedAt U V n) := by
    have ht : (fun x => F (n,x)) = (excludedAt U V n).indicator (fun _ => (1:ℝ)) := by
      ext x
      by_cases hx : x ∈ excludedAt U V n
      · exact (indicator_of_mem (excluded_iff.mpr hx) _).trans (indicator_of_mem hx (fun _ => (1:ℝ))).symm
      · exact (indicator_of_notMem (mt excluded_iff.mp hx) _).trans (indicator_of_notMem hx (fun _ => (1:ℝ))).symm
    rw [ht, integral_indicator_const _ (measurable_excludedAt hU hV n),smul_eq_mul,mul_one]
  have hp : (sampleLaw r ν).real (excluded U V) = ∫ n, μ.real (excludedAt U V n) ∂poissonMeasure r := by
    have hb := integral_indicator_const (μ := sampleLaw r ν) (1:ℝ) (measurable_excluded hU hV)
    rw [smul_eq_mul, mul_one] at hb
    rw [← hb, sampleLaw, integral_prod F hi]
    exact integral_congr_ae (.of_forall he)
  have hm : Integrable (fun n => μ.real (excludedAt U V n)) (poissonMeasure r) :=
    (integrable_const (1:ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
      (.of_forall fun _ => by rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  rw [hp]
  refine hasSum_le (fun n => ?_) (hasSum_integral_poissonMeasure hm)
    (((poisson_first_sum r).mul_right (ν.real U)).add
      ((poisson_pair_sum r).mul_right ((ν.prod ν).real V)))
  simp only [smul_eq_mul]
  have hh := mul_le_mul_of_nonneg_left (excludedAt_bound ν hU hV n)
    (by positivity : 0 ≤ exp (-(r:ℝ)) * (r:ℝ)^n / n.factorial)
  rw [mul_add, ← mul_assoc, ← mul_assoc] at hh
  exact hh

end Kpz.Profile
