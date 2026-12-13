import Kpz.Profile.WaveUniformProbe

/-!
# Testing a Haar line against two matrices

An isotropic rank-one projection has an explicit covariance operator.
Its two coefficients are determined by taking the trace on the identity
and the trace over all matrix units. In particular, no choice of
eigenvectors is needed when the test matrix is random.
-/

noncomputable section

open Matrix MeasureTheory Kpz.Profile.Scatter
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

variable {n : ℕ} [NeZero n]

abbrev Line (n : ℕ) := Plane (Fin n)

omit [NeZero n] in
lemma line_trace {P : Line n} (hp : IsLine P) : trace P.val = 1 := by
  obtain ⟨v,hv,he⟩ := hp
  rw [he,trace_mul_comm,hv]
  simp

lemma line_invariant : Probe.Invariant (lineLaw n) (fun P => P.val) := by
  intro U hu
  let u : unitaryGroup (Fin n) ℂ := ⟨U,mem_unitaryGroup_iff.mpr (mul_eq_one_comm.mp hu)⟩
  exact ⟨rotatePlane u,orbitLaw_invariant (basePlane n) u,fun _ => rfl⟩

private lemma coefficient_system (hn : 1 < n) :
    ∃ c b : ℂ, (∀ Q : SquareMatrix n, Probe.operator (lineLaw n) continuous_subtype_val Q =
      c • Q + (b*trace Q) • 1) ∧ (c+b*n)*n = 1 ∧ c*n^2+b*n = 1 := by
  have ht := (Probe.rotate continuous_subtype_val line_invariant).classify hn
  obtain ⟨c,b,hc⟩ := ht
  have he : ∀ᵐ P ∂lineLaw n, trace P.val = 1 := lineLaw_line.mono fun _ => line_trace
  refine ⟨c,b,hc,?_,?_⟩
  · have hh := Probe.coefficient (μ := lineLaw n) continuous_subtype_val 1
    rw [hc,Matrix.one_mul,trace_add,trace_smul,trace_smul,trace_one,Fintype.card_fin,
      smul_eq_mul,smul_eq_mul,← add_mul] at hh
    refine hh.trans ?_
    rw [show (1:ℂ) = ∫ _P, (1:ℂ) ∂lineLaw n by simp]
    exact integral_congr_ae (he.mono fun P hp => by simp [hp])
  have hh := Probe.matrix_units (μ := lineLaw n) continuous_subtype_val
  have hi (i j : Fin n) :
      Probe.operator (lineLaw n) continuous_subtype_val (single i j 1) i j =
        c + if i=j then b else 0 := by
    by_cases hij : i=j
    · subst j
      simp [hc]
    simp [hc,hij]
  simp only [hi,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true] at hh
  have hz : (∫ p, trace (p.val*p.val) ∂lineLaw n) = 1 := by
    rw [show (1:ℂ) = ∫ _P, (1:ℂ) ∂lineLaw n by simp]
    exact integral_congr_ae (he.mono fun P hp => by simp only [P.property.isIdempotentElem.eq,hp])
  rw [hz] at hh
  linear_combination hh

theorem line_operator (hn : 1 < n) (Q : SquareMatrix n) :
    Probe.operator (lineLaw n) continuous_subtype_val Q =
      (1/((n:ℂ)*(n+1))) • (Q + trace Q • 1) := by
  obtain ⟨c,b,hc,ha,hb⟩ := coefficient_system hn
  have hm : (n:ℂ) ≠ 1 := by exact_mod_cast hn.ne'
  have h₀ : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have he : c=b := by
    apply mul_right_cancel₀ (mul_ne_zero h₀ (sub_ne_zero.mpr hm))
    linear_combination hb - ha
  have hi : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hx : c=1/((n:ℂ)*(n+1)) := by
    rw [eq_div_iff (mul_ne_zero h₀ hi)]
    rw [← he] at ha
    linear_combination ha
  rw [hc,← he,hx,smul_add,smul_smul]

theorem line_first (hn : 1 < n) (Q : SquareMatrix n) :
    (∫ P, trace (Q * P.val) ∂lineLaw n) = trace Q / n := by
  have hi : Integrable (fun P => trace (Q * P.val) • P.val) (lineLaw n) :=
    Coherent.integrable_cont ((continuous_const.matrix_mul continuous_subtype_val).matrix_trace.smul
      continuous_subtype_val)
  have ht := (Matrix.traceLinearMap (Fin n) ℂ ℂ).toContinuousLinearMap.integral_comp_comm hi
  change (∫ P, trace (trace (Q*P.val) • P.val) ∂lineLaw n) =
    trace (Probe.operator (lineLaw n) continuous_subtype_val Q) at ht
  refine Eq.trans ?_ (ht.trans ?_)
  · refine integral_congr_ae (lineLaw_line.mono fun P hp => ?_)
    simp only [trace_smul,smul_eq_mul,line_trace hp,mul_one]
  have h₀ : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have h₁ : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [line_operator hn,trace_smul,trace_add,trace_smul,trace_one,Fintype.card_fin,
    smul_eq_mul,smul_eq_mul]
  field_simp
  ring

theorem line_second (hn : 1 < n) {Q : SquareMatrix n} (hq : Q.IsHermitian) :
    (∫ P, scalar Q P.val ^2 ∂lineLaw n) =
      (work Q + (trace Q).re ^2) / ((n:ℝ)*(n+1)) := by
  have hu := Probe.coefficient (μ := lineLaw n) continuous_subtype_val Q
  have hi : (∫ P, trace (Q * P.val)^2 ∂lineLaw n) =
      (((∫ P, scalar Q P.val^2 ∂lineLaw n) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun P => ?_)
    have hh : conj (trace (Q * P.val)) = trace (Q * P.val) := by
      have hv : P.valᴴ = P.val := P.property.isSelfAdjoint
      rw [starRingEnd_apply,← trace_conjTranspose,conjTranspose_mul,hv,hq.eq,trace_mul_comm]
    simp only [scalar,Complex.ofReal_pow,Complex.conj_eq_iff_re.mp hh]
  have ht : conj (trace Q) = trace Q := by
    rw [starRingEnd_apply,← trace_conjTranspose,hq.eq]
  rw [hi,line_operator hn,Matrix.mul_smul,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,
    trace_smul,trace_add,trace_smul,smul_eq_mul,smul_eq_mul,
    ← Complex.conj_eq_iff_re.mp ht] at hu
  have hh := congrArg Complex.re hu.symm
  have he : (1/((n:ℂ)*(n+1))) = (((1/((n:ℝ)*(n+1))):ℝ):ℂ) := by push_cast; rfl
  rw [he,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hh
  rw [hh,work]
  ring

theorem line_scalar (hn : 1 < n) (Q : SquareMatrix n) :
    (∫ P, scalar Q P.val ∂lineLaw n) = (trace Q).re / n := by
  have hi : Integrable (fun P => trace (Q * P.val)) (lineLaw n) :=
    Coherent.integrable_cont (continuous_const.matrix_mul continuous_subtype_val).matrix_trace
  refine (show (∫ P, scalar Q P.val ∂lineLaw n) =
    (∫ P, trace (Q * P.val) ∂lineLaw n).re from integral_re hi).trans ?_
  rw [line_first hn,← Complex.ofReal_natCast,Complex.div_ofReal_re]

omit [NeZero n] in
lemma screen_trace_real {P T : SquareMatrix n}
    (hp : IsStarProjection P) (ht : IsStarProjection T) :
    trace (T*P) = ((scalar T P : ℝ) : ℂ) := by
  apply Eq.symm
  apply Complex.conj_eq_iff_re.mp
  have h₁ : Pᴴ = P := hp.isSelfAdjoint
  have h₂ : Tᴴ = T := ht.isSelfAdjoint
  rw [starRingEnd_apply,← trace_conjTranspose,conjTranspose_mul,h₁,h₂,trace_mul_comm]

theorem line_delta (hn : 1 < n) {P T : SquareMatrix n}
    (hp : IsStarProjection P) (ht : IsStarProjection T) (h₁ : trace P = 1) (h₂ : trace T = 1) :
    (∫ L, (scalar P L.val - scalar T L.val)^2 ∂lineLaw n) =
      2*(1-scalar T P)/((n:ℝ)*(n+1)) := by
  have hv : (P-T).IsHermitian := by
    have he : Pᴴ=P := hp.isSelfAdjoint
    have hf : Tᴴ=T := ht.isSelfAdjoint
    rw [IsHermitian,conjTranspose_sub,he,hf]
  have he : work P = 1 := by rw [work,hp.isIdempotentElem.eq,h₁,Complex.one_re]
  have hf : work T = 1 := by rw [work,ht.isIdempotentElem.eq,h₂,Complex.one_re]
  have hu := line_second hn hv
  rw [work_sub,he,hf,scalar_comm P T, trace_sub,h₁,h₂,sub_self,Complex.zero_re] at hu
  rw [show (fun L : Line n => (scalar P L.val - scalar T L.val)^2) =
    (fun L : Line n => scalar (P-T) L.val^2) by
    funext L; rw [scalar,scalar,scalar,Matrix.sub_mul,trace_sub,Complex.sub_re]]
  rw [hu]
  ring

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
