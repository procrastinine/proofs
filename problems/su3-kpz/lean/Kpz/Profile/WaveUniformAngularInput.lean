import Kpz.Profile.WaveUniformAngularTransport
import Kpz.Headline.TraceAffine

/-!
# A holomorphic matrix for the angular estimate

The spectral variable is oriented so that the angular denominator
contains the negative cosine term. Reversing the sign of the
derivative leaves its quadratic trace unchanged. The auxiliary
bases used in a factorization are independent of this trace.
-/

noncomputable section

open Matrix MeasureTheory Kpz.Profile.Scatter
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular

variable {Ξ Ω : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω] {μ : Measure Ξ} {ν : Measure Ω}
  {R : ℝ} {n : ℕ} {B : Ξ → SquareMatrix n} {W : Ξ → ℂ → SquareMatrix n}

lemma MatrixInput.negate (h : MatrixInput μ (-R) B W) :
    MatrixInput μ R (fun x => -B x) W := by
  refine ⟨fun i j => (h.derivative i j).neg,h.boundary,?_,?_⟩
  · filter_upwards [h.analytic] with x hx
    refine ⟨hx.regular,hx.centre,fun i j => ?_,hx.determinant,hx.diameter⟩
    simpa only [Complex.ofReal_neg,mul_neg,neg_smul,smul_neg] using hx.derivative i j
  simpa only [work,neg_mul_neg] using h.energy

lemma MatrixInput.pullback {f : Ω → Ξ} (h : MatrixInput μ R B W)
    (hf : MeasurePreserving f ν μ) : MatrixInput ν R (B ∘ f) (W ∘ f) :=
  ⟨fun i j => (h.derivative i j).comp hf.measurable,
    fun i j => (h.boundary i j).comp ((hf.measurable.comp measurable_fst).prodMk measurable_snd),
    hf.quasiMeasurePreserving.ae h.analytic,hf.integrable_comp_of_integrable h.energy⟩

namespace RankOne

open Square.Rotation Groups

variable {ι : Type} [Fintype ι] [NeZero n] {s : ι → RowLabel} {L M : List ι}

abbrev Auxiliary (n : ℕ) (ι : Type) :=
  (ι → Plane (Fin n)) × RotationGroup n × RotationGroup n

abbrev auxiliaryLaw (n : ℕ) [NeZero n] (ι : Type) [Fintype ι] :=
  (ArrayLaw n ι).prod ((haar n).prod (haar n))

theorem auxiliary_draw : Draw (auxiliaryLaw n ι) Prod.fst (fun x => x.2.1) (fun x => x.2.2) :=
  MeasurePreserving.id _

lemma Small.negate {a : RowLabel} (h : Small R a) : Small (-R) a := by
  simpa only [Small,mul_neg,abs_neg] using h

omit [Fintype ι] in
lemma params_negate (hs : ∀ i, Small R (s i)) (z : ℂ) (i : ι) :
    params (fun i => (hs i).negate) z i = params hs (-z) i := by
  simp only [params,Argument.rational,halfShift,Complex.ofReal_neg,mul_neg,neg_mul]

omit [Fintype ι] [NeZero n] in
lemma relative_negate (hs : ∀ i, Small R (s i))
    (T : (ι → Plane (Fin n)) → ι → Plane (Fin n))
    (p : ι → Plane (Fin n)) (z : ℂ) :
    relative (fun i => (hs i).negate) L M T p z = relative hs L M T p (-z) := by
  have hh i : (Argument.rational (-R) (s i) (hs i).negate).value z =
      (Argument.rational R (s i) (hs i)).value (-z) := params_negate hs z i
  simp only [relative,rail,back,hh]

def translate (s : ι → RowLabel) (b : ℝ) (i : ι) : RowLabel :=
  ⟨(s i).v + -b,(s i).r,(s i).positive⟩

namespace Rectangle

variable (D : Rectangle n s L M) (b : ℝ) (hs : ∀ i, Small R (translate s b i))

def translated : Rectangle n (translate s b) L M :=
  ⟨D.map,D.distinct,D.continuous,D.uniform,D.order.translate (-b)⟩

def angular (x : Auxiliary n ι) (w : ℂ) := relative hs L M D.map x.1 (-w)

def slope (x : Auxiliary n ι) := -difference s L M D.map x.1

theorem analytic : MatrixInput (auxiliaryLaw n ι) R D.slope (D.angular b hs) := by
  have h := ((D.translated b).input (fun i => (hs i).negate)).negate
  have hp : MeasurePreserving (@Prod.fst _ (RotationGroup n × RotationGroup n))
      (auxiliaryLaw n ι) (ArrayLaw n ι) := measurePreserving_fst
  have hh := h.pullback hp
  have he : (relative (fun i => (hs i).negate) L M (D.translated b).map) ∘ Prod.fst =
      D.angular b hs := by
    funext x w
    exact relative_negate hs D.map x.1 w
  rw [he] at hh
  exact hh

theorem slope_energy (hn : 1 < n) :
    (∫ x, work (D.slope x) ∂auxiliaryLaw n ι) / n =
      (1-((n:ℝ)^2)⁻¹)*(duration n s L + duration n s M - 2 * D.covariance) := by
  rw [← D.variance hn]
  let f (p : ι → Plane (Fin n)) := work (difference s L M D.map p)
  have hh (x : Auxiliary n ι) : work (D.slope x) = f x.1 := by simp [slope,f,work]
  simp only [hh,auxiliaryLaw,integral_fun_fst f,probReal_univ,one_smul]
  rfl

theorem factored {w : ℂ} (hr : 0 < R) (hw : ‖w‖ ≤ 1) {m : ℕ}
    (hm : 0 < m) (hn : (m:ℝ) ≤ n/100)
    (hf : ∀ i (r : ℕ), r < n →
      Fine n r (params hs (-w) i).re ∧ Fine n r (-(params hs (-w) i).re))
    (hl : 10*(n*elapsed (params hs (-w)) n L) ≤ m)
    (ht : 10*(n*elapsed (params hs (-w)) n M) ≤ m) :
    Factored (auxiliaryLaw n ι) (fun x => D.angular b hs x w) m
      (n*(elapsed (params hs (-w)) n L - elapsed (params hs (-w)) n M)) := by
  have hu : (m:ℝ) ≤ n := by linarith only [hn,Nat.cast_nonneg (α := ℝ) n]
  have hb := (D.translated b).transport hs (-w) auxiliary_draw hr (by rwa [norm_neg])
    hm (by exact_mod_cast hu) hf hl ht
  exact hb.factored (NeZero.pos n) hn

end Rectangle

end RankOne

end Kpz.Profile.UniformColour.Certificate.Angular
