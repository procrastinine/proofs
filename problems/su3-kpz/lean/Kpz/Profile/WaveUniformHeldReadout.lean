import Kpz.Profile.WaveUniformHeldProbe

/-!
# Reading a cell from a common corner

A line at an earlier vertex depends only on the preceding
factors. Refactorization inside a cell uses only the factors
of that cell, so the same line can test both routes.
-/

noncomputable section

open Matrix Real MeasureTheory Kpz.Profile.Scatter
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

open Square.Rotation Groups

variable {n : ℕ} [NeZero n] {ι : Type} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {p : Ω → ι → Line n} {U V : Ω → RotationGroup n}
  {L : List ι} {i : ι} {R : ℝ} {s : ι → RowLabel}

variable {M B : List ι} [IsProbabilityMeasure μ]

def pairing (j : Fin n) (q : RotationGroup n × SquareMatrix n) :=
  scalar (slit q.1.val j) q.2^2

omit [NeZero n] in
lemma pairing_continuous (j : Fin n) : Continuous (pairing j) :=
  (Complex.continuous_re.comp (((slit_continuous j).comp continuous_fst).matrix_mul
    continuous_snd).matrix_trace).pow 2

lemma Rectangle.axis_probe (D : Rectangle n s L M) (hn : 1 < n)
    (hs : Separated s (L++M)) (W : RotationGroup n) (j : Fin n) :
    (∫ a, pairing j (W,difference s L M D.map a) ∂ArrayLaw n ι) =
      ((n:ℝ)-1)/n^2 * (duration n s L + duration n s M - 2*D.covariance) := by
  simp only [pairing]
  exact D.line_probe (T:=slit W.val j) hn hs (slit_star (unit W) j) (slit_trace (unit W) j)

set_option maxHeartbeats 240000 in
theorem Draw.held_probe (h : Draw μ p U V) (A : Side n B) (D : Rectangle n s L M)
    (hn : 1 < n) (hs : Separated s (L++M)) (hd : B.Disjoint (L++M)) (j : Fin n) :
    let f := fun x => scalar (slit (A.basis (p x,U x)).val j) (difference s L M D.map (p x))
    MemLp f 2 μ ∧ (∫ x, f x ^ 2 ∂μ) = ((n:ℝ)-1)/n^2 *
      (duration n s L + duration n s M - 2*D.covariance) := by
  have : Nonempty (Plane (Fin n)) := ⟨basePlane n⟩
  let R := difference s L M D.map
  let W (x : Ω) := A.basis (p x,U x)
  let G (q : Trial n ι) := R q.1
  have hf : Continuous R := difference_continuous L M s D.continuous
  have hmW : Measurable W := A.basis_measurable.comp h.seed
  have hms : Measurable (fun x => R (p x)) := hf.measurable.comp h.array.measurable
  have hm : Measurable G := hf.measurable.comp measurable_fst
  have hg : Supported (L++M) G := fun a b _ => D.local_eq hs a b
  have hi := A.basis_local.independent hg A.basis_measurable hm hd h
  have hv : Continuous (fun q : RotationGroup n × (ι → Line n) => pairing j (q.1,R q.2)) :=
    (pairing_continuous j).comp (continuous_fst.prodMk (hf.comp continuous_snd))
  have : OpensMeasurableSpace (RotationGroup n × (ι → Line n)) := Prod.opensMeasurableSpace
  have hI : Integrable (fun x => pairing j (W x,R (p x))) μ := by
    have he := integrable_image (μ:=μ) hv (hmW.prodMk h.array.measurable)
    exact he
  have hp : Continuous (fun q : RotationGroup n × SquareMatrix n =>
      scalar (slit q.1.val j) q.2) :=
    Complex.continuous_re.comp (((slit_continuous j).comp continuous_fst).matrix_mul
      continuous_snd).matrix_trace
  refine ⟨(memLp_two_iff_integrable_sq
    (hp.measurable.comp (hmW.prodMk hms)).aestronglyMeasurable).mpr hI,?_⟩
  have hej := independent_formula hmW hms hi (pairing_continuous j).measurable hI
  refine hej.trans ?_
  have ht (x : Ω) : (∫ y, pairing j (W x,R (p y)) ∂μ) = ((n:ℝ)-1)/n^2 *
      (duration n s L + duration n s M - 2*D.covariance) := by
    have h₁ : Continuous (fun a => pairing j (W x,R a)) :=
      (pairing_continuous j).comp (continuous_const.prodMk hf)
    have h₂ := integral_map (μ:=μ) h.array.measurable.aemeasurable h₁.aestronglyMeasurable
    rw [h.array.map_eq] at h₂
    refine h₂.symm.trans ?_
    exact D.axis_probe hn hs (W x) j
  simp only [ht,integral_const,probReal_univ,one_smul]

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
