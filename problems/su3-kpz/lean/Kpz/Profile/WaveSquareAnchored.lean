import Kpz.Profile.WaveSquareUniformEntries
import Kpz.Profile.WaveSquareLoop

/-!
# The anchored evaluation of a random square

At the spectral anchor the relative loop is the identity. On a disk
about it the two local variables are bounded, so the moving-parameter
moment estimates give locally uniform convergence of the expected
trace. The radial extension only serves to define a continuous test
on the ambient plane.
-/

noncomputable section

open Matrix Filter Metric MeasureTheory
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Square.Disk

variable {n : ℕ} {μ : ℕ → ProbabilityMeasure (Table n)}
  {ν : ProbabilityMeasure (Table n)}

lemma UniformEntries.matrix (h : UniformEntries μ) (e o : Bool)
    {z : ℕ → ℂ} {R : ℝ} (hz : ∀ j, ‖z j‖ ≤ R) :
    MatrixPowers μ (fun j A => A.read e o (z j)) :=
  fun a c => h.entry (e,o,a,c) hz

namespace Anchor

def left (z : ℂ) := ((1/4:ℝ):ℂ) * -clip 1 z
def right (z : ℂ) := localize 1 (left z)

lemma left_bound (z : ℂ) : ‖left z‖ ≤ 1/4 := by
  rw [left,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos
    (by norm_num : (0:ℝ) < 1/4)]
  exact mul_le_of_le_one_right (by norm_num)
    ((clip_le one_pos z).trans (min_le_left _ _))

lemma right_bound (z : ℂ) : ‖right z‖ ≤ 1/2 :=
  localize_norm (left_bound z) (by norm_num)

lemma denominator (z : ℂ) : 1+left z ≠ 0 := by
  intro he
  have hn := left_bound z
  rw [eq_neg_of_add_eq_zero_right he,norm_neg,norm_one] at hn
  norm_num at hn

lemma left_continuous : Continuous left :=
  continuous_const.mul (clip_continuous one_pos).neg

lemma right_continuous : Continuous right := by
  change Continuous (fun z => left z / (1+((1:ℝ):ℂ)*left z))
  simp only [Complex.ofReal_one,one_mul]
  exact left_continuous.div (continuous_const.add left_continuous) denominator

def test (A : Table n) (z : ℂ) := normalized (Table.ratio (left z) (right z) A)

lemma joint : Continuous (Function.uncurry (test (n := n))) :=
  continuous_const.mul (Table.ratio_continuous.comp
    (continuous_fst.prodMk
      ((left_continuous.comp continuous_snd).prodMk
        (right_continuous.comp continuous_snd)))).matrix_trace

lemma powers (h : UniformEntries μ) (z : ℕ → ℂ) :
    Powers μ (fun j A => test A (z j)) := by
  have hp := h.matrix false false (z := fun j => left (z j)) (fun _ => left_bound _)
  have hr := h.matrix true true (z := fun j => conj (right (z j)))
    (R := 1/2) (fun _ => by rw [Complex.norm_conj]; exact right_bound _)
  exact (hr.adjoint.mul hp).normalized

def expected (ν : ProbabilityMeasure (Table n)) (z : ℂ) :=
  ∫ A : Table n, test A z ∂(ν : Measure (Table n))

theorem converge (h : UniformEntries μ) (ht : Tendsto μ atTop (𝓝 ν)) :
    TendstoLocallyUniformly (fun j => expected (μ j)) (expected ν) atTop :=
  uniform_mean ht joint (fun φ _ => powers (h.along φ)) (powers (h.limit ht))

def mark (q : ℝ) (z : ℂ) := -(q:ℂ) + ((1/4*q:ℝ):ℂ) * z

lemma mark_eq {q : ℝ} (hq : 0 < q) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    near q (mark q z) = left z ∧ far q (mark q z) = right z := by
  have hn : (q:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hk : near q (mark q z) = left z := by
    unfold near mark left
    rw [clip_id one_pos hz]
    push_cast
    field_simp
    ring
  have ha : mark q z ≠ 0 := by
    intro he
    have ht := denominator z
    rw [← hk,near,he,zero_div,sub_zero,add_neg_cancel] at ht
    exact ht rfl
  exact ⟨hk,by rw [← (relation hq ha).2,hk]; rfl⟩

lemma exact_test {q : ℝ} (hq : 0 < q) {z : ℂ} (hz : ‖z‖ ≤ 1) {A : Table n}
    (h : A.Factorization) :
    normalized ((Table.loop q (-q) A)⁻¹ * Table.loop q (mark q z) A) = test A z := by
  have he := mark_eq hq hz
  rw [h.start hq,show (1 : MatrixAt n)⁻¹ = 1 from Matrix.inv_eq_left_inv (Matrix.one_mul _),Matrix.one_mul,Table.loop,he.1,he.2]
  rfl

lemma read {q : ℝ} (hq : 0 < q)
    (h : ∀ᵐ A ∂(ν : Measure (Table n)), A.Factorization) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Circle.anchor q (1/4) (kernelMean (ν : Measure (Table n)) (Table.loop q)) z =
      expected ν z :=
  integral_congr_ae (h.mono fun _ ha => exact_test hq hz ha)

end Anchor

end Kpz.Profile.UniformColour.Certificate.Square.Disk
