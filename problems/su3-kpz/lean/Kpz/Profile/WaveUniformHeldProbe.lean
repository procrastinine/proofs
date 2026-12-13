import Kpz.Profile.WaveUniformFrozenPath
import Kpz.Profile.WaveUniformClassical

/-!
# Reading the rectangle with a rank-one probe

The two sides of a cell share the same initial quotient line.
Every fixed line produces the same second moment by conjugation
invariance. This gives the dimension factor without choosing a
measurable basis for the line.
-/

noncomputable section

open Matrix Real MeasureTheory Kpz.Profile.Scatter
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

open Square.Rotation Groups

variable {n : ℕ} [NeZero n] {ι : Type} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {p : Ω → ι → Line n} {U V : Ω → RotationGroup n}
  {L : List ι} {i : ι} {R : ℝ} {s : ι → RowLabel}

def normalLine (T : SquareMatrix n) :=
  ((Real.sqrt ((n:ℝ)-1):ℂ)⁻¹) • ((n:ℂ) • T - 1)

omit [NeZero n] in
lemma normalLine_herm {T : SquareMatrix n} (ht : IsStarProjection T) :
    (normalLine T).IsHermitian := by
  have he : Tᴴ = T := ht.isSelfAdjoint
  rw [Matrix.IsHermitian,normalLine,conjTranspose_smul,conjTranspose_sub,
    conjTranspose_smul,he]
  simp

omit [NeZero n] in
lemma normalLine_zero {T : SquareMatrix n} (ht : trace T = 1) :
    trace (normalLine T) = 0 := by simp [normalLine,trace_smul,ht]

omit [NeZero n] in
lemma normalLine_square (hn : 1 < n) {T : SquareMatrix n}
    (ht : IsStarProjection T) (ht' : trace T = 1) :
    trace (normalLine T * normalLine T) = n := by
  let b := Real.sqrt ((n:ℝ)-1)
  have h : 1 < (n:ℝ) := by exact_mod_cast hn
  have hb : (b:ℂ)^2 = (n:ℂ)-1 := by
    rw [← Complex.ofReal_pow,show b^2 = (n:ℝ)-1 from Real.sq_sqrt (by linarith)]
    push_cast
    rfl
  have hp : (b:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by unfold b; positivity)
  rw [normalLine,Matrix.mul_smul,Matrix.smul_mul,Matrix.sub_mul,Matrix.one_mul,
    Matrix.mul_sub,Matrix.mul_one,Matrix.smul_mul,Matrix.mul_smul,
    ht.isIdempotentElem.eq,trace_smul,trace_smul,trace_sub,trace_sub,trace_sub,
    trace_smul,trace_smul,ht',trace_one,Fintype.card_fin]
  simp only [smul_eq_mul]
  change (b:ℂ)⁻¹ * ((b:ℂ)⁻¹ * _) = _
  field_simp
  rw [hb]
  ring

omit [NeZero n] in
lemma normalLine_scalar (hn : 1 < n) (T : SquareMatrix n) {X : SquareMatrix n}
    (hx : trace X = 0) :
    scalar T X ^ 2 = ((n:ℝ)-1)/n^2 * scalar (normalLine T) X ^ 2 := by
  let b := Real.sqrt ((n:ℝ)-1)
  have h : 1 < (n:ℝ) := by exact_mod_cast hn
  have hb : b^2 = (n:ℝ)-1 := Real.sq_sqrt (by linarith)
  have hp : 0 < b := by unfold b; positivity
  have he : scalar (normalLine T) X = b⁻¹ * (n * scalar T X) := by
    rw [scalar,normalLine,Matrix.smul_mul,Matrix.sub_mul,Matrix.one_mul,
      Matrix.smul_mul,trace_smul,trace_sub,trace_smul,hx]
    simp [scalar,b]
  rw [he,mul_pow,inv_pow,hb,mul_pow]
  field_simp

variable {M : List ι}

theorem Rectangle.line_probe (D : Rectangle n s L M) (hn : 1 < n)
    (hs : Separated s (L++M)) {T : SquareMatrix n} (ht : IsStarProjection T) (ht' : trace T = 1) :
    (∫ p, scalar T (difference s L M D.map p)^2 ∂ArrayLaw n ι) =
      ((n:ℝ)-1)/n^2 * (duration n s L + duration n s M - 2*D.covariance) := by
  rw [← D.one_probe hn hs (normalLine_herm ht) (normalLine_zero ht')
    (normalLine_square hn ht ht'),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [array_lines (n:=n) (ι:=ι),D.uniform.quasiMeasurePreserving.ae array_lines]
    with p hp hp'
  exact normalLine_scalar hn T (by
    rw [difference,trace_sub,current_traceless s L p hp,current_traceless s M _ hp',sub_self])

lemma Rectangle.local_eq (D : Rectangle n s L M) (hs : Separated s (L++M))
    (a b : ι → Line n) (hab : ∀ i ∈ L++M, a i = b i) :
    difference s L M D.map a = difference s L M D.map b := by
  have he (i : ι) (hi : i ∈ M) : D.map a i = D.map b i :=
    product_unique s (hs.perm D.order.perm) (fun _ _ => by rw [D.order.factors,D.order.factors,
      product_congr _ hab]) _ (List.mem_append_left _ hi)
  exact congrArg₂ (· - ·) (current_local s L a b (fun _ hi => hab _ (List.mem_append_left _ hi)))
    (current_local s M (D.map a) (D.map b) he)

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
