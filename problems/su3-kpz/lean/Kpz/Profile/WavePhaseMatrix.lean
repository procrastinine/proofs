import Kpz.Profile.WavePhaseProducts
import Kpz.Profile.CoherentSymmetric

/-!
# Oblique projections on the orbit of a complex line

The symmetric-power construction already gives a probability measure
on rank-one orthogonal projections. We use those same projections here
and take the ordinary matrix trace as the linear probe. Every overlap
is real and lies in the unit interval.
-/

noncomputable section

open Matrix MeasureTheory Kpz.Lax Filter
open scoped Matrix.Norms.L2Operator ComplexConjugate Topology

namespace Kpz.Profile.PhaseWord

open Scatter

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
lemma compression (x : Fin d → ℂ) (A : Matrix (Fin d) (Fin d) ℂ) :
    Pz x * A * Pz x = trace (Pz x * A) • Pz x := by
  rw [Pz,vecMulVec_mul,trace_vecMulVec,vecMulVec_mul_vecMulVec,vecMulVec_smul,
    dotProduct_comm]

omit [NeZero d] in
lemma trace_lines (x y : Fin d → ℂ) :
    trace (Pz x * Pz y) = (Complex.normSq (star x ⬝ᵥ y) : ℂ) := by
  rw [Pz,Pz,vecMulVec_mul_vecMulVec,vecMulVec_smul,trace_smul,trace_vecMulVec,
    smul_eq_mul,dotProduct_comm x,Matrix.star_dotProduct y,Complex.star_def,
    Complex.mul_conj]

variable {P Q : Plane (Fin d)}

omit [NeZero d] in
def overlap (P Q : Plane (Fin d)) : ℝ := (trace (P.val * Q.val)).re

lemma overlap_eq (hP : P ∈ orbit (firstLine d)) (hQ : Q ∈ orbit (firstLine d)) :
    (overlap P Q : ℂ) = trace (P.val * Q.val) := by
  obtain ⟨x,_,hx⟩ := orbit_line P hP
  obtain ⟨y,_,hy⟩ := orbit_line Q hQ
  rw [overlap,hx,hy,trace_lines,Complex.ofReal_re]

lemma overlap_nonneg (hP : P ∈ orbit (firstLine d)) (hQ : Q ∈ orbit (firstLine d)) :
    0 ≤ overlap P Q := by
  obtain ⟨x,_,hx⟩ := orbit_line P hP
  obtain ⟨y,_,hy⟩ := orbit_line Q hQ
  rw [overlap,hx,hy,trace_lines,Complex.ofReal_re]
  exact Complex.normSq_nonneg _

omit [NeZero d] in
lemma overlap_comm (P Q : Plane (Fin d)) : overlap P Q = overlap Q P := by
  rw [overlap,overlap,trace_mul_comm]

lemma line_compression (hP : P ∈ orbit (firstLine d)) (A : Matrix (Fin d) (Fin d) ℂ) :
    P.val * A * P.val = trace (P.val * A) • P.val := by
  obtain ⟨x,_,hx⟩ := orbit_line P hP
  rw [hx,compression]

lemma line_pair (hP : P ∈ orbit (firstLine d)) (hQ : Q ∈ orbit (firstLine d))
    (hp : 0 < overlap P Q) : LinePair P.val Q.val (overlap P Q) := by
  refine ⟨P.property,Q.property,?_,?_,hp⟩
  · rw [overlap_eq hP hQ,line_compression hP]
  · rw [overlap_comm,overlap_eq hQ hP,line_compression hQ]

lemma overlap_le_one (hP : P ∈ orbit (firstLine d)) (hQ : Q ∈ orbit (firstLine d)) :
    overlap P Q ≤ 1 := by
  have hn : P.val ≠ 0 := by
    obtain ⟨x,hx,he⟩ := orbit_line P hP
    have ht : trace P.val = 1 := by
      rw [he,Pz,trace_vecMulVec,dotProduct_comm,unitVector_norm,hx,Complex.ofReal_one]
    intro hp
    rw [hp,trace_zero] at ht
    exact zero_ne_one ht
  have hp := norm_pos_iff.mpr hn
  have h := norm_mul_le (P.val * Q.val) P.val
  rw [line_compression hP,← overlap_eq hP hQ,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg (overlap_nonneg hP hQ)] at h
  apply (le_of_mul_le_mul_right h hp).trans
  refine (norm_mul_le _ _).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _) (P.property.norm_le _)).trans
    (Q.property.norm_le _)

/-- A reflected argument uses the negative adjoint of the direct projection. -/
def oriented (reflected : Bool) (P Q : Plane (Fin d)) :=
  if reflected then -oblique (trace (P.val * Q.val)) Q.val P.val
  else oblique (trace (P.val * Q.val)) P.val Q.val

lemma oriented_reflected (hP : P ∈ orbit (firstLine d)) (hQ : Q ∈ orbit (firstLine d)) :
    oriented true P Q = -star (oriented false P Q) := by
  simp only [oriented, ↓reduceIte, Bool.false_eq_true, oblique,star_smul,
    star_mul, P.property.isSelfAdjoint.star_eq, Q.property.isSelfAdjoint.star_eq,
    ← overlap_eq hP hQ,star_inv₀,Complex.star_def,Complex.conj_ofReal]

lemma oriented_bound (hP : P ∈ orbit (firstLine d)) (hQ : Q ∈ orbit (firstLine d))
    (hp : 0 < overlap P Q) (b : Bool) :
    ‖oriented b P Q‖ ≤ cost (overlap P Q) := by
  have hh := line_pair hP hQ hp
  rw [oriented,← overlap_eq hP hQ]
  split
  · rw [norm_neg]
    exact hh.swap.oblique_bound
  · exact hh.oblique_bound

def probe (q : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ →L[ℂ] ℂ :=
  ((Matrix.traceLinearMap (Fin d) ℂ ℂ).comp (LinearMap.mulLeft ℂ q)).toContinuousLinearMap

omit [NeZero d] in
@[simp] lemma probe_apply (q A : Matrix (Fin d) (Fin d) ℂ) :
    probe q A = trace (q * A) := rfl

omit [NeZero d] in
lemma continuous_overlap : Continuous fun p : Plane (Fin d) × Plane (Fin d) =>
    overlap p.1 p.2 :=
  Complex.continuous_re.comp (((continuous_subtype_val.comp continuous_fst).matrix_mul
    (continuous_subtype_val.comp continuous_snd)).matrix_trace)

omit [NeZero d] in
lemma measurable_oriented (b : Bool) :
    Measurable fun p : Plane (Fin d) × Plane (Fin d) => oriented b p.1 p.2 := by
  have ht := ((Matrix.traceLinearMap (Fin d) ℂ ℂ).toContinuousLinearMap).continuous.measurable
  have hp : Measurable fun p : Plane (Fin d) × Plane (Fin d) => p.1.val :=
    measurable_subtype_coe.comp measurable_fst
  have hq : Measurable fun p : Plane (Fin d) × Plane (Fin d) => p.2.val :=
    measurable_subtype_coe.comp measurable_snd
  unfold oriented oblique
  cases b
  · exact ((ht.comp (hp.mul hq)).inv).smul (hp.mul hq)
  · exact (((ht.comp (hp.mul hq)).inv).smul (hq.mul hp)).neg

variable {ι : Type*} {A : Finset ι} {z : ι → ℂ}

theorem line_product_bound (q : Matrix (Fin d) (Fin d) ℂ)
    (P Q : ι → Plane (Fin d)) (b : ι → Bool) (E J : Plane (Fin d))
    (hp : ∀ i ∈ A, P i ∈ orbit (firstLine d)) (hq : ∀ i ∈ A, Q i ∈ orbit (firstLine d))
    (ho : ∀ i ∈ A, 0 < overlap (P i) (Q i))
    (he : E ∈ orbit (firstLine d)) (hj : J ∈ orbit (firstLine d))
    (hc : 0 < overlap E J) {w h : ℂ} {M t : ℝ}
    (hn : Nearby w (point w h t)) (ht : t ≠ 0) (hm : 1 ≤ M)
    (hw : ∀ i ∈ A, Separated w (z i) M ∧ Separated (point w h t) (z i) M)
    (hz : ∀ i ∈ A, ∀ j ∈ A, ‖(z j - z i)⁻¹‖ ≤ M) :
    let R := fun i => oriented (b i) (P i) (Q i)
    ‖(Complex.I * (t:ℂ))⁻¹ *
      (observable z (probe q) (moved z R w h t (trace (E.val * J.val)) E.val J.val) A -
        observable z (probe q) R A)‖ ≤
      (‖probe q‖ * A.card.factorial * A.card * (8*M*factorBound M*‖h‖) *
        (M * factorBound M^2)^A.card) *
      (cost (overlap E J) * ∏ i ∈ A, cost (overlap (P i) (Q i))) := by
  rw [← overlap_eq he hj]
  exact (line_pair he hj hc).moved_bound hn ht hm hw hz
    (fun i hi => oriented_bound (hp i hi) (hq i hi) (ho i hi) (b i)) _

set_option maxHeartbeats 600000 in
/-- The full first variation of the ordinary trace product. The only
continuity hypothesis on the moving line is convergence in probability. -/
theorem line_product_limit [DecidableEq ι] {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {l : Filter α} [l.IsCountablyGenerated]
    (q : Matrix (Fin d) (Fin d) ℂ) (P Q : ι → Ω → Plane (Fin d))
    (b : ι → Bool) {w u : ι} (ha : A.Nonempty) (hw : w ∉ A) (hu : u ∉ A)
    (hzw : Set.InjOn z (↑(insert w A) : Set ι))
    (hzu : Set.InjOn z (↑(insert u A) : Set ι))
    (hwu : z u = conj (z w)) (hn : z w ≠ conj (z w))
    (hb : b w = false) (hb' : b u = true) (hp : P u = P w) (hq : Q u = Q w)
    (hmP : ∀ i, Measurable (P i)) (hmQ : ∀ i, Measurable (Q i))
    (hc : ∀ᵐ ω ∂μ, 0 < overlap (P w ω) (Q w ω))
    {t : α → ℝ} {E : α → Ω → Plane (Fin d)}
    (ht : Tendsto t l (𝓝 0)) (ht' : ∀ᶠ a in l, t a ≠ 0)
    (he : TendstoInMeasure μ (fun a ω => (E a ω).val) l (fun ω => (P w ω).val))
    (hem : ∀ a, Measurable (E a)) (hel : ∀ a, ∀ᵐ ω ∂μ, E a ω ∈ orbit (firstLine d))
    (h : ℂ) :
    let R := fun ω i => oriented (b i) (P i ω) (Q i ω)
    TendstoInMeasure μ (fun a ω => (Complex.I * (t a : ℂ))⁻¹ *
      (observable z (probe q) (moved z (R ω) (z w) h (t a)
        (trace ((E a ω).val * (Q w ω).val)) (E a ω).val (Q w ω).val) A -
        observable z (probe q) (R ω) A)) l
      (fun ω => h * observable z (probe q) (R ω) (insert w A) +
        conj h * observable z (probe q) (R ω) (insert u A)) := by
  let R := fun ω i => oriented (b i) (P i ω) (Q i ω)
  let τ := (Matrix.traceLinearMap (Fin d) ℂ ℂ).toContinuousLinearMap
  refine moved_in_measure z (R := R) (Q := fun ω => (Q w ω).val) τ ha hw hu hzw hzu hwu hn
    ht ht' he (fun a => measurable_subtype_coe.comp (hem a))
    (measurable_subtype_coe.comp (hmQ w)) ?_ ?_ ?_ (probe q) h
  · intro i
    have hm := (measurable_oriented (d := d) (b i)).comp ((hmP i).prodMk (hmQ i))
    exact hm
  · intro a
    filter_upwards [hel a] with ω hω
    exact ⟨(E a ω).property.isIdempotentElem,line_compression hω _⟩
  · filter_upwards [hc] with ω hω
    refine ⟨?_, ?_, ?_⟩
    · change trace ((P w ω).val * (Q w ω).val) ≠ 0
      intro hz
      rw [overlap,hz,Complex.zero_re] at hω
      exact (lt_irrefl _ hω)
    · unfold R oriented
      rw [hb]
      rfl
    · unfold R oriented
      rw [hb',hp,hq]
      rfl

end Kpz.Profile.PhaseWord
