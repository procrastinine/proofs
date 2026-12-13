import Kpz.Profile.WavePhaseCoupling
import Kpz.Profile.WavePhaseCauchy

/-!
# Continuity of a line as the spectral point varies

The distance of two orthogonal projections of rank one is the square
root of one minus their overlap. The two-point density therefore bounds
the probability of every displacement of the line in operator norm.
-/

noncomputable section

open Matrix MeasureTheory Kpz.Lax Filter
open scoped Matrix.Norms.L2Operator ComplexConjugate Topology

namespace Kpz.Profile.PhaseWord

open Scatter
open scoped ENNReal

variable {d : ℕ} [NeZero d] {a : ℝ}

variable {P Q : Plane (Fin d)}

lemma overlap_self (hp : P ∈ orbit (firstLine d)) : overlap P P = 1 := by
  rw [overlap,show P.val * P.val = P.val from P.property.isIdempotentElem]
  obtain ⟨x,hx,he⟩ := orbit_line P hp
  rw [he,Pz,trace_vecMulVec,dotProduct_comm,unitVector_norm,hx,Complex.ofReal_one,Complex.one_re]

lemma line_norm (hp : P ∈ orbit (firstLine d)) : ‖P.val‖ = 1 := by
  have hn : P.val ≠ 0 := by
    intro h
    have ht := overlap_self hp
    rw [overlap,h,zero_mul,trace_zero,Complex.zero_re] at ht
    exact zero_ne_one ht
  have hh : ‖star P.val * P.val‖ = ‖P.val‖ * ‖P.val‖ := CStarRing.norm_star_mul_self
  rw [P.property.isSelfAdjoint.star_eq,P.property.isIdempotentElem.eq] at hh
  apply mul_left_cancel₀ (norm_ne_zero_iff.mpr hn)
  rw [mul_one,← hh]

lemma oriented_norm (hp : P ∈ orbit (firstLine d)) (hq : Q ∈ orbit (firstLine d))
    (b : Bool) : ‖oriented b P Q‖^2 = cost (overlap P Q)^2 := by
  have he : ‖P.val * Q.val‖^2 = overlap P Q := by
    rw [sq,← CStarRing.norm_self_mul_star,star_mul,Q.property.isSelfAdjoint.star_eq,
      P.property.isSelfAdjoint.star_eq,← Matrix.mul_assoc, Matrix.mul_assoc P.val Q.val,
      Q.property.isIdempotentElem.eq,line_compression hp,← overlap_eq hp hq,norm_smul,
      Complex.norm_real,Real.norm_of_nonneg (overlap_nonneg hp hq),line_norm hp,mul_one]
  have hh : ‖oriented false P Q‖^2 = cost (overlap P Q)^2 := by
    rw [oriented,ite_eq_right (by decide),oblique,norm_smul,← overlap_eq hp hq,norm_inv,
      Complex.norm_real,Real.norm_of_nonneg (overlap_nonneg hp hq),mul_pow,he,cost,inv_pow,inv_pow,
      Real.sq_sqrt (overlap_nonneg hp hq)]
    by_cases ho : overlap P Q = 0
    · simp [ho]
    field_simp
  cases b
  · exact hh
  · rwa [oriented_reflected hp hq,norm_neg,norm_star]

theorem oriented_square_diverges (hd : 2 ≤ d) (hq : Q ∈ orbit (firstLine d)) (b : Bool) :
    ¬ Integrable (fun P => ‖oriented b P Q‖^2) (orbitLaw (firstLine d)) := by
  intro hi
  apply line_cost_square_diverges hd hq
  exact hi.congr ((orbitLaw_supported _).mono fun _ hp => oriented_norm hp hq b)

private lemma projection_cube (hp : P ∈ orbit (firstLine d))
    (hq : Q ∈ orbit (firstLine d)) :
    (P.val-Q.val)^3 = ((1-overlap P Q:ℝ):ℂ) • (P.val-Q.val) := by
  have hP : P.val * P.val = P.val := P.property.isIdempotentElem
  have hQ : Q.val * Q.val = Q.val := Q.property.isIdempotentElem
  calc
    _ = (P.val+Q.val-P.val*Q.val-Q.val*P.val)*(P.val-Q.val) := by
      rw [pow_succ,sq,sub_mul,mul_sub P.val,mul_sub Q.val,hP,hQ]
      congr 1
      abel
    _ = _ := by
      rw [sub_mul,sub_mul,add_mul,mul_sub,mul_sub,mul_sub,mul_sub,hP,hQ,
        Matrix.mul_assoc P.val Q.val Q.val,Matrix.mul_assoc Q.val P.val P.val,hP,hQ,
        line_compression hp,line_compression hq,trace_mul_comm Q.val,Complex.ofReal_sub,
        Complex.ofReal_one,overlap_eq hp hq,sub_smul,one_smul,smul_sub]
      abel

theorem line_distance (hp : P ∈ orbit (firstLine d)) (hq : Q ∈ orbit (firstLine d)) :
    ‖P.val-Q.val‖^2 = 1-overlap P Q := by
  by_cases he : P.val = Q.val
  · have hh := Subtype.ext he
    rw [hh,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),overlap_self hq,sub_self]
  have hs := P.property.isSelfAdjoint.sub Q.property.isSelfAdjoint
  have he₂ := hs.norm_pow_two_pow 1
  have he₄ := hs.norm_pow_two_pow 2
  norm_num only [Nat.reducePow] at he₂ he₄
  rw [show (P.val-Q.val)^4 = (P.val-Q.val)^3 * (P.val-Q.val) by rw [← pow_succ],
    projection_cube hp hq,smul_mul_assoc,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr (overlap_le_one hp hq)),← sq,he₂] at he₄
  apply mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr he)))
  exact (show ‖P.val-Q.val‖^2 * ‖P.val-Q.val‖^2 = ‖P.val-Q.val‖^4 by ring).trans he₄.symm

omit [NeZero d] in
lemma measurable_movement (d : ℕ) (ε : ℝ) :
    MeasurableSet {p : Plane (Fin d) × Plane (Fin d) | ε ≤ ‖p.1.val - p.2.val‖} :=
  measurableSet_le measurable_const (((measurable_subtype_coe.comp measurable_fst).sub
    (measurable_subtype_coe.comp measurable_snd)).norm)

theorem pairLaw_movement (d : ℕ) [NeZero d] (ha : a ∈ Set.Ioc (0:ℝ) 1)
    {ε : ℝ} (he : 0 < ε) :
    (pairLaw d a).real {p | ε ≤ ‖p.1.val - p.2.val‖} ≤ a / (ε^2)^d := by
  let μ := orbitLaw (firstLine d)
  have hp := ha.1
  have hb : 0 ≤ a / (ε^2)^d := by positivity
  have hle : (μ.prod μ).real {p | ε ≤ ‖p.1.val-p.2.val‖} ≤ 1 :=
    (measureReal_mono (μ := μ.prod μ) (Set.subset_univ _)).trans_eq (by simp [μ])
  refine (density_set_le (μ := μ.prod μ) (g := pairDensity d a)
    (measurable_movement d ε) hb ?_).trans (mul_le_of_le_one_right hb hle)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (orbitLaw_supported (firstLine d)),
    Measure.quasiMeasurePreserving_snd.ae (orbitLaw_supported (firstLine d))] with p hx hy hmem
  have hdist : ε^2 ≤ 1-overlap p.1 p.2 := by
    rw [← line_distance hx hy]
    exact pow_le_pow_left₀ he.le hmem 2
  have hd := kernel_away (d-1) ha ⟨overlap_nonneg hx hy,overlap_le_one hx hy⟩
    (pow_pos he 2) hdist
  rw [Nat.sub_add_cancel (NeZero.one_le : 1 ≤ d)] at hd
  exact ENNReal.ofReal_le_ofReal hd

variable {α Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {l : Filter α} {E : α → Ω → Plane (Fin d)} {P₀ : Ω → Plane (Fin d)}

theorem line_continuity {z : α → ℂ} {w : ℂ}
    (hw : 0 < w.im) (hz : Tendsto z l (𝓝 w)) (hne : ∀ᶠ i in l, w ≠ z i)
    (hlaw : ∀ᶠ i in l, MeasurePreserving (fun ω => (E i ω, P₀ ω)) μ
      (pairLaw d (relative w (z i)))) :
    TendstoInMeasure μ (fun i ω => (E i ω).val) l (fun ω => (P₀ ω).val) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε he
  have hup : ∀ᶠ i in l, 0 < (z i).im :=
    (Complex.continuous_im.continuousAt.tendsto.comp hz).eventually (lt_mem_nhds hw)
  have ht : Tendsto (fun i => relative w (z i)/(ε^2)^d) l (𝓝 0) := by
    simpa only [zero_div] using (relative_tendsto hw hz).div_const ((ε^2)^d)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hlaw,hup,hne] with i hi hi' hi''
  exact (hi.measureReal_preimage (measurable_movement d ε).nullMeasurableSet).trans_le
    (pairLaw_movement d (relative_mem hw hi' hi'') he)

end Kpz.Profile.PhaseWord
