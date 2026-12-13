import Kpz.Profile.WaveUniformSlitPath

/-!
# The error from keeping the initial quotient line fixed

Subtract the linear fluctuation of the matrix current, tested
against the quotient at the start of the path. The remainder
still has exactly centred increments, so its second moment only
needs the one-step estimate and the expected overlap loss.
-/

noncomputable section

open Matrix Real MeasureTheory Kpz.Profile.Scatter
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

open Square.Rotation Groups

variable {n : ℕ} [NeZero n] {ι : Type} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {p : Ω → ι → Line n} {U V : Ω → RotationGroup n}
  {L : List ι} {i : ι} {R : ℝ} {s : ι → RowLabel}

omit [NeZero n] [Fintype ι] in
lemma scalar_spin {T : SquareMatrix n} (ht : trace T=1) (p : ι → Line n) (i : ι) :
    scalar T (spin s p i) = (s i).r * mark T (p i) := by
  rw [scalar,spin,Matrix.mul_smul,trace_smul,Matrix.mul_sub,Matrix.mul_smul,
    Matrix.mul_one,trace_sub,trace_smul,ht]
  simp [mark,scalar]

omit [NeZero n] [Fintype ι] in
lemma current_local (s : ι → RowLabel) (A : List ι) (p q : ι → Line n)
    (h : ∀ i ∈ A, p i = q i) : current s A p = current s A q := by
  refine congrArg List.sum (List.map_congr_left ?_)
  intro i hi
  simp only [spin,h _ hi]

variable (hs : ∀ i, Small R (s i)) (w : ℂ) (j : Fin n) (c : ℝ)

def held (B : List ι) (q : Trial n ι) := slit ((side n hs B w).basis q).val j

def remainder (B A : List ι) (q : Trial n ι) :=
  logCut hs w j (A++B) q - logCut hs w j B q - c * scalar (held hs w j B q) (current s A q.1)

def frozenStep (B A : List ι) (i : ι) (q : Trial n ι) :=
  frozenError (params hs w i).re (c*(s i).r)
    ((side n hs (A++B) w).basis q).val (held hs w j B q) j

omit [Fintype ι] in
lemma held_local (B : List ι) : Supported B (held hs w j B) := by
  intro a b W he
  exact congrArg (fun X : RotationGroup n => slit X.val j) ((side n hs B w).basis_local a b W he)

omit [Fintype ι] in
lemma remainder_local (B A : List ι) : Supported (A++B) (remainder hs w j c B A) := by
  intro a b W he
  have he' k hk := he k (List.mem_append_right A hk)
  have hp := current_local s A a b (fun k hk => he k (List.mem_append_left B hk))
  simp only [remainder,logCut_local hs w j _ a b W he,logCut_local hs w j _ a b W he',
    held_local hs w j B a b W he',hp]

omit [Fintype ι] in
lemma frozenStep_local (B A : List ι) (i : ι) (P : Line n) :
    Supported (A++B) (fun q => frozenStep hs w j c B A i q P) := by
  intro a b W he
  have he' k hk := he k (List.mem_append_right A hk)
  simp only [frozenStep,(side n hs (A++B) w).basis_local a b W he,held_local hs w j B a b W he']

lemma remainder_measurable (B A : List ι) : Measurable (remainder hs w j c B A) := by
  have hm : Measurable (fun q : Trial n ι => scalar (held hs w j B q) (current s A q.1)) := by
    have hc : Continuous (fun q : RotationGroup n × (ι → Line n) =>
        scalar (slit q.1.val j) (current s A q.2)) :=
      Complex.continuous_re.comp (((slit_continuous j).comp continuous_fst).matrix_mul
        ((current_continuous s A).comp continuous_snd)).matrix_trace
    have : OpensMeasurableSpace (RotationGroup n × (ι → Line n)) := Prod.opensMeasurableSpace
    have hf := hc.measurable.comp ((side n hs B w).basis_measurable.prodMk measurable_fst)
    exact hf
  exact ((logCut_measurable hs w j _).sub (logCut_measurable hs w j _)).sub
    (measurable_const.mul hm)

lemma frozenStep_measurable (B A : List ι) (i : ι) :
    Measurable (Function.uncurry (frozenStep hs w j c B A i)) := by
  have hm : Continuous (fun q : RotationGroup n × Line n => mark (slit q.1.val j) q.2) :=
    (Complex.continuous_re.comp (((slit_continuous j).comp continuous_fst).matrix_mul
      (continuous_subtype_val.comp continuous_snd)).matrix_trace).sub continuous_const
  have hv := hm.measurable.comp (((side n hs B w).basis_measurable.comp
    (measurable_fst (β:=Line n))).prodMk measurable_snd)
  have ht := (stepLog_measurable hs w j (A++B) i).sub (hv.const_mul (c*(s i).r))
  exact ht

omit [Fintype ι] in
lemma remainder_next (B A : List ι) (i : ι) (q : Trial n ι) (hi : IsLine (q.1 i)) :
    remainder hs w j c B (i::A) q =
      remainder hs w j c B A q + frozenStep hs w j c B A i q (q.1 i) := by
  have ht : trace (held hs w j B q) = 1 := slit_trace (unit _) _
  have he : current s (i::A) q.1 = spin s q.1 i + current s A q.1 := rfl
  rw [remainder,List.cons_append,logCut_cons hs w j q i _ hi,he,scalar_add,scalar_spin ht,
    remainder,frozenStep,frozenError]
  ring

variable [IsProbabilityMeasure μ]

lemma Draw.frozenStep_mem (h : Draw μ p U V) (B A : List ι) (i : ι) :
    MemLp (fun x => frozenStep hs w j c B A i (p x,U x) (p x i)) 2 μ := by
  have hm := (frozenStep_measurable hs w j c B A i).comp (h.seed.prodMk (h.line i).measurable)
  let a := (params hs w i).re
  refine MemLp.of_bound hm.aestronglyMeasurable
    (2*a^2+|a|+|siteMean a j|+|c*(s i).r|) ?_
  filter_upwards [(h.line i).quasiMeasurePreserving.ae lineLaw_line] with x hx
  change ‖frozenStep hs w j c B A i (p x,U x) (p x i)‖ ≤ _
  rw [Real.norm_eq_abs,frozenStep,frozenError,freshLog]
  refine (abs_sub _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add (increment_bound (unit _) hx a j) le_rfl)) ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (mark_bound (slit_star (unit _) j) hx)

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
