import Kpz.Profile.WaveUniformHaarLines
import Kpz.Profile.WaveUniformInputs

/-!
# The clock of a sum of line projections

A line of width r contributes r²/(n+1) to the time parameter.
After summing all independent contributions, the normalized trace
differs from that time by the usual factor 1−1/n² from removing
the scalar part of each matrix.
-/

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Kpz.Profile.Scatter
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

variable {n : ℕ} {ι : Type}

section Independent

variable [NeZero n] [Fintype ι]

abbrev ArrayLaw (n : ℕ) [NeZero n] (ι : Type) [Fintype ι] :=
  Measure.pi (fun _ : ι => lineLaw n)

lemma array_lines : ∀ᵐ p ∂ArrayLaw n ι, ∀ i, IsLine (p i) :=
  ae_all_iff.mpr fun i =>
    (measurePreserving_eval (fun _ : ι => lineLaw n) i).quasiMeasurePreserving.ae lineLaw_line

lemma array_independent : iIndepFun
    (fun i : ι => Function.eval i : ι → (ι → Plane (Fin n)) → Plane (Fin n)) (ArrayLaw n ι) :=
  iIndepFun_pi (μ := fun _ => lineLaw n) (X := fun _ => id) fun _ => aemeasurable_id

lemma array_eval (i : ι) (f : Plane (Fin n) → ℝ) (hf : Measurable f) :
    (∫ p, f (p i) ∂ArrayLaw n ι) = ∫ P, f P ∂lineLaw n := by
  have hm : MeasurePreserving (Function.eval i) (ArrayLaw n ι) (lineLaw n) :=
    measurePreserving_eval (fun _ => lineLaw n) _
  exact (integral_map (μ := ArrayLaw n ι) hm.measurable.aemeasurable
    (f := f) hf.aestronglyMeasurable).symm.trans (congrArg (fun ν => ∫ P, f P ∂ν) hm.map_eq)

lemma array_pair {i j : ι} (hij : i ≠ j)
    {f : Plane (Fin n) × Plane (Fin n) → ℝ} (hf : Continuous f) :
    (∫ p, f (p i,p j) ∂ArrayLaw n ι) =
      ∫ p, ∫ q, f (p i,q j) ∂ArrayLaw n ι ∂ArrayLaw n ι := by
  have hc : Continuous (fun p : ι → Plane (Fin n) => f (p i,p j)) :=
    hf.comp ((continuous_apply i).prodMk (continuous_apply j))
  exact independent_formula (measurable_pi_apply i) (measurable_pi_apply j)
    (array_independent.indepFun hij) hf.measurable (Coherent.integrable_cont hc)

lemma array_overlap {i j : ι} (hij : i ≠ j) :
    (∫ p, overlap (p i) (p j) ∂ArrayLaw n ι) = 0 := by
  refine (array_pair hij (overlap_continuous (n := n))).trans ?_
  apply integral_eq_zero_of_ae
  filter_upwards [array_lines (n := n) (ι := ι)] with p hp
  exact (array_eval j (overlap (p i)) (overlap_left (p i))).trans (overlap_mean (hp i))

end Independent

def duration (n : ℕ) (s : ι → RowLabel) (L : List ι) :=
  (L.map fun i => (s i).r ^ 2 / ((n:ℝ)+1)).sum

def scalar (X Y : SquareMatrix n) := (trace (X * Y)).re

lemma scalar_comm (X Y : SquareMatrix n) : scalar X Y = scalar Y X := by
  rw [scalar,scalar,trace_mul_comm]

lemma scalar_add (X Y Z : SquareMatrix n) : scalar X (Y + Z) = scalar X Y + scalar X Z := by
  rw [scalar,scalar,scalar,Matrix.mul_add,trace_add,Complex.add_re]

lemma work_add (X Y : SquareMatrix n) : work (X + Y) = work X + work Y + 2 * scalar X Y := by
  simp only [work,scalar,Matrix.add_mul,Matrix.mul_add,trace_add,trace_mul_comm Y X,Complex.add_re]
  ring

lemma work_sub (X Y : SquareMatrix n) : work (X - Y) = work X + work Y - 2 * scalar X Y := by
  simp only [work,scalar,Matrix.sub_mul,Matrix.mul_sub,trace_sub,trace_mul_comm Y X,Complex.sub_re]
  ring

variable (s : ι → RowLabel) (L : List ι)

lemma spin_pair (p : ι → Plane (Fin n)) (i j : ι) :
    scalar (spin s p i) (spin s p j) = (s i).r * (s j).r * overlap (p i) (p j) := by
  rw [scalar,spin,spin,Matrix.smul_mul,Matrix.mul_smul,trace_smul,trace_smul,
    smul_eq_mul,smul_eq_mul,← mul_assoc,← Complex.ofReal_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rfl

variable {Ξ : Type} [TopologicalSpace Ξ] [CompactSpace Ξ] [MeasurableSpace Ξ]
  [OpensMeasurableSpace Ξ] {ν : Measure Ξ} [IsFiniteMeasure ν]
  {F G : Ξ → SquareMatrix n}

lemma scalar_integrable (hf : Continuous F) (hg : Continuous G) :
    Integrable (fun x => scalar (F x) (G x)) ν :=
  Coherent.integrable_cont (Complex.continuous_re.comp (hf.matrix_mul hg).matrix_trace)

lemma work_integrable (hf : Continuous F) : Integrable (fun x => work (F x)) ν :=
  scalar_integrable hf hf

variable [Fintype ι] [NeZero n]

lemma term_expectation {i j : ι} (hij : i ≠ j) :
    (∫ p, scalar (spin s p i) (spin s p j) ∂ArrayLaw n ι) = 0 := by
  simp_rw [spin_pair]
  rw [integral_const_mul,array_overlap hij,mul_zero]

lemma term_rest {i : ι} (hi : i ∉ L) :
    (∫ p, scalar (spin s p i) (current s L p) ∂ArrayLaw n ι) = 0 := by
  induction L with
  | nil => simp [current,scalar]
  | cons j L ih =>
    obtain ⟨hij,hin⟩ := not_or.mp (mt List.mem_cons.mpr hi)
    have he (p : ι → Plane (Fin n)) : current s (j :: L) p = spin s p j + current s L p := rfl
    simp_rw [he,scalar_add]
    rw [integral_add (scalar_integrable (spin_continuous _ _) (spin_continuous _ _))
      (scalar_integrable (spin_continuous _ _) (current_continuous _ _)),
      term_expectation _ hij,ih hin,zero_add]

lemma spin_variance (i : ι) :
    (∫ p, work (spin s p i) ∂ArrayLaw n ι) = (s i).r ^ 2 * (1 - (n:ℝ)⁻¹) := by
  have he : ∀ᵐ p ∂ArrayLaw n ι, work (spin s p i) = (s i).r ^ 2 * (1 - (n:ℝ)⁻¹) := by
    filter_upwards [array_lines (n := n) (ι := ι)] with p hp
    change scalar (spin s p i) (spin s p i) = _
    rw [spin_pair,overlap_self (hp i),sq]
  rw [integral_congr_ae he,integral_const,probReal_univ,one_smul]

theorem current_variance (hn : L.Nodup) :
    (∫ p, work (current s L p) ∂ArrayLaw n ι) / n =
      (1-((n:ℝ)^2)⁻¹)*duration n s L := by
  induction L with
  | nil => simp [work,current,duration]
  | cons i L ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hn
    have he (p : ι → Plane (Fin n)) : current s (i :: L) p = spin s p i + current s L p := rfl
    have hf := spin_continuous (n := n) s i
    have hg := current_continuous (n := n) s L
    simp_rw [he,work_add]
    have hiw : Integrable (fun p => work (spin s p i) + work (current s L p)) (ArrayLaw n ι) :=
      (work_integrable hf).add (work_integrable hg)
    rw [integral_add hiw
      ((scalar_integrable hf hg).const_mul _),
      integral_add (work_integrable hf) (work_integrable hg),integral_const_mul,term_rest s L hi,
      mul_zero,add_zero,add_div,ih hl,spin_variance]
    change _ = _ * ((s i).r ^ 2 / ((n:ℝ)+1) + duration n s L)
    rw [mul_add]
    congr 1
    have h := NeZero.pos n
    field_simp
    ring

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
