import Kpz.Profile.WaveUniformCumulative

/-!
# Orthogonal increments along each route

When a new factor acts on a flag its centred log quotient has
zero mean and a second moment independent of the entering frame.
The resulting variance adds over any consecutive part of a path.
-/

noncomputable section

open Matrix Real MeasureTheory Kpz.Profile.Scatter
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

open Square.Rotation Groups

variable {n : ℕ} [NeZero n] {ι : Type} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {p : Ω → ι → Line n} {U V : Ω → RotationGroup n}
  {L : List ι} {i : ι} {R : ℝ} {s : ι → RowLabel}

omit [NeZero n] in
lemma screen_continuous {k : ℕ} (hk : k ≤ n) :
    Continuous (fun U : RotationGroup n => screen U.val hk) := by
  have he : Continuous (fun U : RotationGroup n => columns U.val hk) :=
    continuous_matrix fun i j => continuous_subtype_val.matrix_elem i (Fin.castLE hk j)
  exact he.matrix_mul he.matrix_conjTranspose

omit [NeZero n] in
lemma slit_continuous (j : Fin n) :
    Continuous (fun U : RotationGroup n => slit U.val j) := by
  have he : Continuous (fun U : RotationGroup n => axis U.val j) :=
    continuous_matrix fun i _ => continuous_subtype_val.matrix_elem i j
  exact he.matrix_mul he.matrix_conjTranspose

lemma freshLog_measurable (t : ℝ) (j : Fin n) :
    Measurable (fun q : RotationGroup n × Line n => freshLog t q.1.val j q.2) := by
  have hm {k} (hk : k ≤ n) :
      Continuous (fun q : RotationGroup n × Line n => scalar (screen q.1.val hk) q.2.val) :=
    Complex.continuous_re.comp (((screen_continuous hk).comp continuous_fst).matrix_mul
      (continuous_subtype_val.comp continuous_snd)).matrix_trace
  have hf {k} (hk : k ≤ n) :
      Measurable (fun q : RotationGroup n × Line n =>
        logStretch t (scalar (screen q.1.val hk) q.2.val)) :=
    ((measurable_const.add (measurable_const.mul (hm hk).measurable)).log).div_const _
  exact (((hf j.isLt).sub (hf j.isLt.le)).sub measurable_const).sub measurable_const

variable (hs : ∀ i, Small R (s i)) (w : ℂ) (j : Fin n)

def stepLog (L : List ι) (i : ι) (q : Trial n ι) (P : Line n) :=
  freshLog (params hs w i).re ((side n hs L w).basis q).val j P

omit [Fintype ι] in
lemma stepLog_local (L : List ι) (i : ι) (P : Line n) :
    Supported L (fun q => stepLog hs w j L i q P) := by
  intro a b W he
  exact congrArg (fun X : RotationGroup n => freshLog (params hs w i).re X.val j P)
    ((side n hs L w).basis_local a b W he)

lemma stepLog_measurable (L : List ι) (i : ι) :
    Measurable (Function.uncurry (stepLog hs w j L i)) :=
  by
  let H (q : Trial n ι × Line n) := ((side n hs L w).basis q.1,q.2)
  have hh : Measurable H :=
    ((side n hs L w).basis_measurable.comp measurable_fst).prodMk measurable_snd
  have ht := (freshLog_measurable (params hs w i).re j).comp hh
  exact ht

variable [IsProbabilityMeasure μ]

lemma Draw.stepLog_mem (h : Draw μ p U V) (L : List ι) (i : ι) :
    MemLp (fun x => stepLog hs w j L i (p x,U x) (p x i)) 2 μ := by
  have hm : Measurable (fun x => stepLog hs w j L i (p x,U x) (p x i)) :=
    by
    have hv := (stepLog_measurable hs w j L i).comp (h.seed.prodMk (h.line i).measurable)
    exact hv
  let a := (params hs w i).re
  refine MemLp.of_bound hm.aestronglyMeasurable (2*a^2 + |a| + |siteMean a j|) ?_
  filter_upwards [(h.line i).quasiMeasurePreserving.ae lineLaw_line] with x hx
  rw [Real.norm_eq_abs,stepLog,freshLog]
  exact (abs_sub _ _).trans (add_le_add (increment_bound (unit _) hx a j) le_rfl)

omit [Fintype ι] in
lemma logVariance_append (A B : List ι) :
    logVariance hs w j (A ++ B) = logVariance hs w j A + logVariance hs w j B := by
  simp [logVariance]

theorem Draw.logCut_section (h : Draw μ p U V) (A B : List ι) (hd : (A++B).Nodup) :
    MemLp (fun x => logCut hs w j (A++B) (p x,U x) - logCut hs w j B (p x,U x)) 2 μ ∧
    (∫ x, (logCut hs w j (A++B) (p x,U x) - logCut hs w j B (p x,U x))^2 ∂μ)
      = logVariance hs w j A := by
  induction A with
  | nil => simp [logVariance]
  | cons i A ih =>
    obtain ⟨hi,hA⟩ := List.nodup_cons.mp hd
    obtain ⟨hm,he⟩ := ih hA
    let Y (q : Trial n ι) := logCut hs w j (A++B) q - logCut hs w j B q
    have hY : Supported (A++B) Y := by
      intro a b W hab
      exact congrArg₂ (· - ·) (logCut_local hs w j (A++B) a b W hab)
        (logCut_local hs w j B a b W (fun k hk => hab k (List.mem_append_right _ hk)))
    have hmY : Measurable Y := (logCut_measurable hs w j _).sub (logCut_measurable hs w j _)
    have hG := h.stepLog_mem hs w j (A++B) i
    have hv := h.variance hi hY hmY hm _ (stepLog_local hs w j _ _)
      (stepLog_measurable hs w j _ _) hG (fun _ => freshLog_mean (unit _) _ _)
    have hx : (fun x => logCut hs w j (i::A++B) (p x,U x) - logCut hs w j B (p x,U x)) =ᵐ[μ]
        (fun x => Y (p x,U x) + stepLog hs w j (A++B) i (p x,U x) (p x i)) := by
      filter_upwards [(h.line i).quasiMeasurePreserving.ae lineLaw_line] with x hx
      dsimp only [Y,stepLog,List.cons_append]
      rw [logCut_cons hs w j _ _ _ hx]
      ring
    refine ⟨(hm.add hG).ae_eq hx.symm,?_⟩
    refine (integral_congr_ae (hx.mono (fun _ h => congrArg (· ^ 2) h))).trans ?_
    refine hv.trans ?_
    simp only [Y,he,stepLog,freshLog_variance (unit _),integral_const,probReal_univ,
      one_smul,logVariance,List.map_cons,List.sum_cons,add_comm]

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
