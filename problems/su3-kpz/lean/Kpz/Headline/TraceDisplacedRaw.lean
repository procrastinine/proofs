import Kpz.Headline.TraceDisplacedLaw

/-!
# Exact exponents of translated Poisson means

We evaluate the signed sampling law with the spectral multiplier
at a translated rapidity. The imaginary part is linear in the two
coefficients. Its real attenuation is the integral against the
absolute value of the combined weight.
-/

noncomputable section

open Real Matrix Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ComplexConjugate NNReal ProbabilityTheory

namespace Kpz.Headline.Static

open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell
open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate
open Kpz.Profile.UniformColour.Certificate.Clock Kpz.Profile.UniformColour.Certificate.Clock.Data
open Kpz.Profile.Gauge Kpz.LaxFamily

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [Nonempty X] {D : Cut Ω} {d : ℕ} [NeZero d] [NeZero (d-1)]
  {Q q : Matrix (Fin d) (Fin d) ℂ}
  {F : Ω → Fin (d-1) → ℝ × ℝ → ℂ} {u : SignedLaw X}
  {A P T : Ω → ℝ} {κ : Kernel ℝ Y}
  {n : ℕ} {S : Setting n d} {hS : IsDefiningSU S}
  {J : JointRows hS q Q κ}


namespace Correlation

open Kpz.Profile.Cut.JointRows


variable {B M N ε b : ℝ} {C : Cutoff} {w : RowIndex d → ℝ → ℝ}
  {r : ℝ≥0} {ν : Measure X} {E : Set X} {i : X → RowIndex d × Bool}
  {v : X → ℝ}

def displacedBand (J : JointRows hS q Q κ) (C : Cutoff) (j : Fin 2) (M s : ℝ) (p : ℝ × Y) :=
  ∫ z, Cut.density C j M z * J.phase p (z.1,z.2+s) ∂rowMeasure d

def displacedDamping (J : JointRows hS q Q κ) (C : Cutoff) (j : Fin 2) (M s : ℝ) (p : ℝ × Y) :=
  ∫ z, |Cut.density C j M z| * J.loss p (z.1,z.2+s) ∂rowMeasure d

def displacedLoss (J : JointRows hS q Q κ) (C : Cutoff) (ε N x t b : ℝ) (p : ℝ × Y) :=
  ∫ z, |rowWeight C (ε*N) N x t z.1 z.2| * J.loss p (z.1,z.2+N*b) ∂rowMeasure d

omit [NeZero (d-1)] in
lemma displacedBand_zero (J : JointRows hS q Q κ) (C : Cutoff) (j : Fin 2) (M : ℝ) :
    displacedBand J C j M 0 = J.band C j M := by
  funext p
  simp [displacedBand,JointRows.band,Cut.weighted]

omit [NeZero (d-1)] in
lemma displacedDamping_zero (J : JointRows hS q Q κ) (C : Cutoff) (j : Fin 2) (M : ℝ) :
    displacedDamping J C j M 0 = J.damping C j M := by
  funext p
  simp [displacedDamping,JointRows.damping,Cut.weighted]

omit [NeZero (d-1)] in
lemma offset_phase_integrable (J : JointRows hS q Q κ) {f : RowIndex d × ℝ → ℝ}
    (hf : Integrable f (rowMeasure d)) (s : ℝ) (p : ℝ × Y) :
    Integrable (fun z => f z * J.phase p (z.1,z.2+s)) (rowMeasure d) := by
  apply integrable_weighted_at (g:=fun p z => J.phase p (z.1,z.2+s)) (A:=1) hf _ _ p
  · exact fun p => J.measurable_phase.comp
      (measurable_const.prodMk (measurable_fst.prodMk (measurable_snd.add_const _)))
  exact fun p _ => J.phase_bound p _

omit [NeZero (d-1)] in
lemma offset_loss_integrable (J : JointRows hS q Q κ) {f : RowIndex d × ℝ → ℝ}
    (hf : Integrable f (rowMeasure d)) (s : ℝ) (p : ℝ × Y) :
    Integrable (fun z => |f z| * J.loss p (z.1,z.2+s)) (rowMeasure d) := by
  apply integrable_weighted_at (g:=fun p z => J.loss p (z.1,z.2+s)) (A:=2) hf.abs _ _ p
  · exact fun p => J.measurable_loss.comp
      (measurable_const.prodMk (measurable_fst.prodMk (measurable_snd.add_const _)))
  exact fun p _ => J.loss_bound p _

omit [Nonempty X] [NeZero (d-1)] in
private lemma field_offset [IsProbabilityMeasure ν] (J : JointRows hS q Q κ)
    (ha : MeasurableSet E) (hi : Measurable i) (hv : Measurable v)
    (hw : Integrable (fun z => w z.1 z.2) (rowMeasure d))
    (hs : SamplesRows w volume fun f =>
      (r:ℝ) * ∫ z, E.indicator (fun y => f (i y) (v y)) z ∂ν)
    (s : ℝ) (p : ℝ × Y) :
    poissonPhase r ν (J.field E i (fun y => v y+s) p) =
      (∫ z, w z.1 z.2 * J.phase p (z.1,z.2+s) ∂rowMeasure d) ∧
    poissonLoss r ν (J.field E i (fun y => v y+s) p) =
      (∫ z, |w z.1 z.2| * J.loss p (z.1,z.2+s) ∂rowMeasure d) := by
  have hf : Measurable (fun y : (RowIndex d × Bool) × ℝ => J.signed p y.1 (y.2+s)) :=
    (J.signed_at p).comp (measurable_fst.prodMk (measurable_snd.add_const s))
  constructor
  · have h := hs (fun j u => (J.signed p j (u+s)).im) hf.im
      ⟨1,fun j u => (Complex.abs_im_le_norm _).trans_eq (J.signed_unit p j _)⟩
    rw [J.field_phase ha hi (hv.add_const _),row_integral (offset_phase_integrable J hw s p)]
    refine h.2.tsum_eq.symm.trans (tsum_congr fun j => ?_)
    refine integral_congr_ae (.of_forall fun u => ?_)
    exact J.signed_phase_test (fun k _ => w k u) p j (u+s)
  have h := hs (fun j u => 1-(J.signed p j (u+s)).re) (measurable_const.sub hf.re)
    ⟨2,fun j u => by
      have he := (Complex.abs_re_le_norm _).trans_eq (J.signed_unit p j (u+s))
      exact abs_le.mpr ⟨by linarith [(abs_le.mp he).2],by linarith [(abs_le.mp he).1]⟩⟩
  rw [J.field_loss ha hi (hv.add_const _),row_integral (offset_loss_integrable J hw s p)]
  refine h.2.tsum_eq.symm.trans (tsum_congr fun j => ?_)
  refine integral_congr_ae (.of_forall fun u => ?_)
  exact J.signed_loss_test (fun k _ => w k u) p j (u+s)


omit [NeZero (d-1)] in
lemma displacedLoss_nonneg (J : JointRows hS q Q κ) (C : Cutoff) (ε N x t b : ℝ)
    (p : ℝ × Y) : 0 ≤ displacedLoss J C ε N x t b p :=
  integral_nonneg (fun _ => mul_nonneg (abs_nonneg _) (J.loss_nonneg p _))

omit [NeZero (d-1)] in
lemma displacedLoss_le (J : JointRows hS q Q κ) (hw : Cell.Window C d B ε N)
    (x t b : ℝ) (p : ℝ × Y) :
    displacedLoss J C ε N x t b p ≤
      |x| *N^2*displacedDamping J C 0 (ε*N) (N*b) p +
      |t| *N^3*displacedDamping J C 1 (ε*N) (N*b) p := by
  have hi j := offset_loss_integrable J (density_integrable hw.bounds hw.wide j) (N*b) p
  have hg := offset_loss_integrable J (rowWeight_integrable hw.bounds hw.wide N x t) (N*b) p
  unfold displacedDamping displacedLoss
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hi 0).const_mul (|x| *N^2)) ((hi 1).const_mul (|t| *N^3))]
  refine integral_mono hg (((hi 0).const_mul _).add ((hi 1).const_mul _)) (fun z => ?_)
  simp only
  rw [weight_eq]
  apply (mul_le_mul_of_nonneg_right (abs_add_le _ _) (J.loss_nonneg _ _)).trans_eq
  rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg (pow_nonneg hw.scale.le 2),
    abs_of_nonneg (pow_nonneg hw.scale.le 3)]
  ring

omit [NeZero (d-1)] in
private lemma combined (J : JointRows hS q Q κ) (hw : Cell.Window C d B ε N)
    (x t b : ℝ) (p : ℝ × Y) :
    (∫ z, rowWeight C (ε*N) N x t z.1 z.2 * J.phase p (z.1,z.2+N*b) ∂rowMeasure d) =
      x*N^2*displacedBand J C 0 (ε*N) (N*b) p +
      t*N^3*displacedBand J C 1 (ε*N) (N*b) p := by
  have hi j := offset_phase_integrable J (density_integrable hw.bounds hw.wide j) (N*b) p
  unfold displacedBand
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hi 0).const_mul (x*N^2)) ((hi 1).const_mul (t*N^3))]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only
  rw [weight_eq]
  ring


omit [Nonempty X] in
private lemma real_coordinates [IsProbabilityMeasure ν] {g : X → ℂ} {a b : ℝ}
    (hg : Measurable g) (hu : ∀ x, ‖g x‖=1)
    (ha : poissonLoss r ν g = a) (hb : poissonPhase r ν g = b) :
    (∫ s, sampleProduct g s ∂sampleLaw r ν) =
      Complex.exp (-(a:ℂ)+(b:ℂ)*Complex.I) := by
  rw [poisson_product _ _ hg hu,← ha,← hb]
  apply congrArg Complex.exp
  apply Complex.ext <;> simp [poissonLoss,poissonPhase]; ring

omit [NeZero (d-1)] [Nonempty X] in
private lemma mean_offset (J : JointRows hS q Q κ) (hw : Cell.Window C d B ε N)
    {Ψ : ℝ → ℝ → ℝ → ℝ} {m : ℕ} {H R x t : ℝ}
    (u : CoupledDistribution X Q Ψ m H N ε R x t) (hs : u.Samples C) (b : ℝ) (p : ℝ × Y) :
    meanProduct u.r u.ν (J.field u.A u.idx (fun y => N*(u.l y).v + N*b)) p =
      Complex.exp (-(displacedLoss J C ε N x t b p:ℂ) +
        ((x*N^2*displacedBand J C 0 (ε*N) (N*b) p +
          t*N^3*displacedBand J C 1 (ε*N) (N*b) p : ℝ):ℂ) * Complex.I) := by
  let v := fun y => N*(u.l y).v
  let V := J.field u.A u.idx (fun y => v y+N*b)
  have hv : Measurable v := measurable_const.mul u.marks.rapidity
  unfold CoupledDistribution.Samples at hs
  have h := field_offset (E:=u.A) (i:=u.idx) (v:=fun y => N*(u.l y).v)
    (r:=u.r) (ν:=(u.ν:Measure X)) (w:=rowWeight C (ε*N) N x t) J u.quantum u.index hv
    (rowWeight_integrable hw.bounds hw.wide N x t) (by exact hs) (N*b) p
  have hm : Measurable (V p) := (J.field_measurable u.quantum u.index (hv.add_const (N*b))).comp
    measurable_prodMk_left
  exact real_coordinates (ν:=(u.ν:Measure X)) (r:=u.r) (g:=V p) hm (J.field_unit u.A u.idx (fun y => v y+N*b) p) h.2
    (h.1.trans (combined J hw x t b p))

lemma displacedMean_eq (J : JointRows hS q Q κ) (hw : Cell.Window C d B ε N)
    (x t b : ℝ) (p : ℝ × Y) :
    displacedMean J hw.bounds hw.positive N x t b p =
      Complex.exp (-(displacedLoss J C ε N x t b p:ℂ) +
        ((x*N^2*displacedBand J C 0 (ε*N) (N*b) p +
          t*N^3*displacedBand J C 1 (ε*N) (N*b) p : ℝ):ℂ) * Complex.I) := by
  unfold displacedMean displacedField
  simp_rw [mul_add]
  exact mean_offset J hw _ (hw.samples Q zero_lt_one le_rfl x t) b p

end Correlation
end Kpz.Headline.Static
