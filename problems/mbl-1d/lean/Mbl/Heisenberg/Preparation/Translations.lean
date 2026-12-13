module

public import Mbl.Heisenberg.Disorder
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Group.Measure

/-!
# Counting translated failures

For an event on N uniform fields, average the indicators over finitely
many shifts of size at most one. Every translated cube fits in the cube
of radius two, so a counting bound costs only a factor of 2^N.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open MeasureTheory Finset Mbl.Intervals Mbl.Probability.Front
open scoped ENNReal

namespace Translates

variable {ι : Type*} [Fintype ι]

/-- Cube in the physical, unscaled field variables. -/
def cube (ι : Type*) (a : ℝ) : Set (ι → ℝ) := Set.univ.pi fun _ => Set.Icc (-a) a

omit [Fintype ι] in
lemma mem_cube {x : ι → ℝ} {a : ℝ} : x ∈ cube ι a ↔ ∀ i, |x i| ≤ a := by
  simp only [cube,Set.mem_pi,Set.mem_univ,forall_const,Set.mem_Icc,abs_le]

/-- Use the same constant density on cubes of either size. -/
def reference (ι : Type*) [Fintype ι] (a : ℝ) : Measure (ι → ℝ) :=
  (ENNReal.ofReal (1/2))^(Fintype.card ι) • volume.restrict (cube ι a)

lemma unit_law : Measure.pi (fun _ : ι => singleField) = reference ι 1 := by
  apply Measure.pi_eq
  intro s hs
  rw [reference,cube,volume_pi, Measure.restrict_pi_pi, smul_apply,
    smul_eq_mul,Measure.pi_pi]
  simp only [singleField, smul_apply,smul_eq_mul,prod_mul_distrib,prod_const,card_univ]

lemma mass : reference ι 2 Set.univ = (2 : ℝ≥0∞)^(Fintype.card ι) := by
  rw [reference,smul_apply,Measure.restrict_apply_univ,cube,volume_pi,
    Measure.pi_pi,smul_eq_mul]
  simp only [Real.volume_Icc,prod_const,card_univ,← mul_pow,
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2)]
  norm_num

instance : IsFiniteMeasure (reference ι 2) := by
  constructor
  rw [mass]
  finiteness

lemma translates {E : Set (ι → ℝ)} (hE : MeasurableSet E) {u : ι → ℝ} (hu : ∀ i, |u i| ≤ 1) :
    (Measure.pi (fun _ : ι => singleField)).real E ≤
      (reference ι 2).real ((fun x => x + u) ⁻¹' E) := by
  rw [measureReal_def,measureReal_def]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  rw [unit_law,reference,reference,smul_apply,smul_apply,
    Measure.restrict_apply hE,Measure.restrict_apply (hE.preimage (measurable_id'.add_const u)),
    smul_eq_mul,smul_eq_mul]
  apply mul_le_mul_right
  rw [← measure_preimage_add_right volume u (E ∩ cube ι 1)]
  apply measure_mono
  intro x hx
  refine ⟨hx.1,mem_cube.mpr fun i => ?_⟩
  have h₁ := (mem_cube.mp hx.2) i
  change |x i + u i| ≤ 1 at h₁
  rw [abs_le] at h₁ ⊢
  constructor <;> linarith [abs_le.mp (hu i)]

variable {J : Type*} [Fintype J] {K : ℝ}

/-- An integral of a finite sum of indicators. The reference point need
not be uniquely determined by the translated sample. -/
lemma average {E : Set (ι → ℝ)} (hE : MeasurableSet E) (u : J → ι → ℝ)
    (hu : ∀ j i, |u j i| ≤ 1)
    (h : ∀ x : ι → ℝ, ∀ S : Finset J, (∀ j ∈ S, x + u j ∈ E) → S.card ≤ K) :
    (Fintype.card J:ℝ) * (Measure.pi (fun _ : ι => singleField)).real E ≤
      2^(Fintype.card ι) * K := by
  classical
  let A := fun j => (fun x => x + u j) ⁻¹' E
  let μ := reference ι 2
  have hm (j : J) : MeasurableSet (A j) := hE.preimage (measurable_id.add_const _)
  have hi (j : J) (_ : j ∈ univ) : Integrable ((A j).indicator (1 : (ι → ℝ) → ℝ)) μ :=
    (integrable_const _).indicator (hm j)
  have hb (x : ι → ℝ) : (∑ j, (A j).indicator (1 : (ι → ℝ) → ℝ) x) ≤ K := by
    let S := univ.filter (fun j => x ∈ A j)
    have hc := h x S (fun j hj => (mem_filter.mp hj).2)
    simp only [Set.indicator,Pi.one_apply,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact hc
  calc
    _ = ∑ _j : J, (Measure.pi (fun _ : ι => singleField)).real E := by simp
    _ ≤ ∑ j, μ.real (A j) := sum_le_sum fun j _ => translates hE (hu j)
    _ = ∫ x, ∑ j, (A j).indicator 1 x ∂μ := by
      rw [integral_finsetSum univ hi]
      exact sum_congr rfl fun j _ => (integral_indicator_one (hm j)).symm
    _ ≤ ∫ _x, K ∂μ := integral_mono (integrable_finsetSum _ hi) (integrable_const _) hb
    _ = _ := by rw [integral_const,smul_eq_mul,measureReal_def]; simp [μ,mass]

variable {I : Finset ℤ} {E : Set (ℤ → ℝ)}

lemma cylinder (hm : MeasurableSet[localSpace field I] E) :
    ∃ S : Set (↥I → ℝ), MeasurableSet S ∧ I.restrict ⁻¹' S = E := by
  have hl : localSpace field (I : Set ℤ) ≤ MeasurableSpace.comap
      (I.restrict : (ℤ → ℝ) → ↥I → ℝ) inferInstance := by
    apply iSup₂_le
    intro i hi D hd
    obtain ⟨V,hV,rfl⟩ := hd
    exact ⟨(fun x : ↥I → ℝ => x ⟨i,hi⟩) ⁻¹' V,hV.preimage (measurable_pi_apply _),rfl⟩
  exact hl E hm

lemma probability (hm : MeasurableSet[localSpace field I] E) (u : J → ℤ → ℝ)
    (hu : ∀ j, ∀ i ∈ I, |u j i| ≤ 1)
    (h : ∀ ω : ℤ → ℝ, ∀ S : Finset J, (∀ j ∈ S, ω + u j ∈ E) → S.card ≤ K) :
    (Fintype.card J:ℝ) * disorder.real E ≤ 2^I.card * K := by
  obtain ⟨D,hD,rfl⟩ := cylinder hm
  have he : disorder.real (I.restrict ⁻¹' D) =
      (Measure.pi (fun _ : ↥I => singleField)).real D := by
    rw [measureReal_def,disorder,← Measure.map_apply I.measurable_restrict hD,
      Measure.infinitePi_map_restrict]
    rfl
  rw [he,← Fintype.card_coe I]
  refine average hD (fun j => I.restrict (u j)) (fun j i => hu j i i.property) ?_
  intro x S hs
  let ω : ℤ → ℝ := fun i => if hi : i ∈ I then x ⟨i,hi⟩ else 0
  exact h ω S fun j hj => by
    change I.restrict (ω + u j) ∈ D
    have hx : I.restrict (ω + u j) = x + I.restrict (u j) := by
      funext i
      simp [Finset.restrict,ω]
    exact hx ▸ hs j hj

lemma upper (hm : MeasurableSet[localSpace field I] E) (u : J → ℤ → ℝ)
    (hu : ∀ j, ∀ i ∈ I, |u j i| ≤ 1)
    (h : ∀ ω : ℤ → ℝ, ∀ S : Finset J, (∀ j ∈ S, ω + u j ∈ E) → S.card ≤ K)
    [Nonempty J] : LocalUpper field disorder I E (2^I.card * K / Fintype.card J) := by
  intro V hV
  have he := ((ProbabilityTheory.indep_iSup_of_disjoint field_le fields_independent
    (disjoint_compl_right (a := (I:Set ℤ)))).indepSet_of_measurableSet hm hV).measure_inter_eq_mul
  have hp := (le_div_iff₀' (by positivity : 0 < (Fintype.card J:ℝ))).mpr (probability hm u hu h)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hp measureReal_nonneg)
  simp only [measureReal_def,he,ENNReal.toReal_mul,le_refl]

end Translates

end Mbl.Heisenberg
