import Kpz.Profile.WaveUniformCurrent

/-!
# The finite rectangle and its dimension factor

On one side of the crossing the two lists of lines are independent
and uniform. On the other side they again have this product law.
In the covariance the first list is read before the crossing and
the second after it. Both the normalization and the two opposite
orientations follow from the exact products.
-/

noncomputable section

open Matrix MeasureTheory Kpz.Profile.Scatter
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

variable {n : ℕ} [NeZero n] {ι : Type} [Fintype ι]
  {s : ι → RowLabel} {L M : List ι} {R : ℝ}

structure Rectangle (n : ℕ) [NeZero n] (s : ι → RowLabel) (L M : List ι) where
  map : (ι → Plane (Fin n)) → ι → Plane (Fin n)
  distinct : (L ++ M).Nodup
  continuous : Continuous map
  uniform : MeasurePreserving map (ArrayLaw n ι) (ArrayLaw n ι)
  order : Reorders s (L ++ M) (M ++ L) map

namespace Rectangle

theorem exists_of_separated (n : ℕ) [NeZero n] (hn : (L ++ M).Nodup)
    (hs : ∀ i ∈ L, ∀ j ∈ M, (s i).v ≠ (s j).v) :
    Nonempty (Rectangle n s L M) := by
  classical
  have hν : Invariant (fun _ : ι => lineLaw n) := fun _ => orbitLaw_invariant _
  obtain ⟨T,ht,hc,hm⟩ := Crossing.block hν hn hs
  exact ⟨⟨T,hn,hc,hm,ht⟩⟩

variable (D : Rectangle n s L M)

def covariance := (∫ p, scalar (current s L p) (current s M (D.map p)) ∂ArrayLaw n ι) *
  n / ((n:ℝ)^2 - 1)

theorem input (hs : ∀ i, Small R (s i)) :
    MatrixInput (ArrayLaw n ι) R (difference s L M D.map) (relative hs L M D.map) :=
  matrix_input hs L M D.continuous D.uniform array_lines

theorem two_paths (hs : ∀ i, Small R (s i)) (hr : 0 < R) :
    ∀ᵐ p ∂ArrayLaw n ι,
      difference s L M D.map p = current s L (D.map p) - current s M p ∧
      ∀ w : ℂ, ‖w‖ ≤ 1 →
        relative hs L M D.map p w = rail hs L (D.map p) w * back hs M p w := by
  filter_upwards [array_lines (n := n) (ι := ι),
    D.uniform.quasiMeasurePreserving.ae array_lines] with p hp hq
  exact ⟨difference_equal hs p D.order hp hq hr (NeZero.pos n),
    fun w hw => relative_equal hs p w D.order hp hq hr hw⟩

include D in
lemma incoming :
    (∫ p, work (current s L p) ∂ArrayLaw n ι) / n =
      (1-((n:ℝ)^2)⁻¹)*duration n s L :=
  current_variance s L (List.nodup_append.mp D.distinct).1

lemma outgoing :
    (∫ p, work (current s M (D.map p)) ∂ArrayLaw n ι) / n =
      (1-((n:ℝ)^2)⁻¹)*duration n s M := by
  have hm : Continuous (fun p : ι → Plane (Fin n) => work (current s M p)) :=
    Complex.continuous_re.comp
      ((current_continuous _ _).matrix_mul (current_continuous _ _)).matrix_trace
  have he := integral_map (μ := ArrayLaw n ι) D.uniform.measurable.aemeasurable hm.aestronglyMeasurable
  rw [D.uniform.map_eq] at he
  rw [← he]
  exact current_variance s M (List.nodup_append.mp D.distinct).2.1

private lemma conversion {n : ℝ} (hn : 1 < n) (a : ℝ) :
    a / n = (1 - (n^2)⁻¹) * (a*n/(n^2-1)) := by
  have hp := zero_lt_one.trans hn
  have hq : n^2 - 1 ≠ 0 := by nlinarith
  field_simp

lemma polarization :
    (∫ p, work (difference s L M D.map p) ∂ArrayLaw n ι) =
      (∫ p, work (current s L p) ∂ArrayLaw n ι) +
      (∫ p, work (current s M (D.map p)) ∂ArrayLaw n ι) -
      2*(∫ p, scalar (current s L p) (current s M (D.map p)) ∂ArrayLaw n ι) := by
  have hf := current_continuous (n := n) s L
  have hg : Continuous (fun p => current s M (D.map p)) := (current_continuous s M).comp D.continuous
  have hi : Integrable (fun p => work (current s L p) + work (current s M (D.map p)))
      (ArrayLaw n ι) := (work_integrable hf).add (work_integrable hg)
  simp only [difference,work_sub]
  rw [integral_sub hi ((scalar_integrable hf hg).const_mul _),
    integral_add (work_integrable hf) (work_integrable hg),integral_const_mul]

theorem variance (hn : 1 < n) :
    (∫ p, work (difference s L M D.map p) ∂ArrayLaw n ι) / n =
      (1-((n:ℝ)^2)⁻¹)*(duration n s L + duration n s M - 2 * D.covariance) := by
  rw [D.polarization,sub_div,add_div,D.incoming,D.outgoing,mul_div_assoc,
    conversion (n := (n:ℝ)) (by exact_mod_cast hn),covariance]
  ring

end Rectangle

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
