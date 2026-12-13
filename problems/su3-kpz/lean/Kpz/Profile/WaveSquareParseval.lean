module

public import Kpz.Profile.WaveSquareHilbert
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Continuous kernels on the circle

Apply Parseval in the second variable before integrating the first.
This computes the Hilbert–Schmidt norm of the integral operator directly
from its kernel with normalized measure in both variables.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal lp

namespace Kpz.Profile.UniformColour.Certificate.Square.Circle

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

abbrev Kernels := C(Point × Point,ℂ)

lemma toLp_norm (f : C(Point,ℂ)) :
    ‖ContinuousMap.toLp 2 law ℂ f‖^2 = ∫ x, ‖f x‖^2 ∂law := by
  apply Complex.ofReal_injective
  have he (u : Space) : ⟪u,u⟫_ℂ = (‖u‖:ℂ)^2 := inner_self_eq_norm_sq_to_K _
  rw [Complex.ofReal_pow,← he,
    ContinuousMap.inner_toLp,← integral_complex_ofReal]
  simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq]

lemma mode_basis (j : ℤ) :
    basis j = ContinuousMap.toLp 2 law ℂ (fourier j) := by
  rw [basis,coe_fourierBasis]

lemma integral_continuous {F : Point × Point → ℂ} (hf : Continuous F) :
    Continuous (fun x => ∫ y, F (x,y) ∂law) := by
  simpa using continuous_parametric_integral_of_continuous
    (μ:=law) (f:=fun x y => F (x,y)) hf (isCompact_univ (X:=Point))

namespace Kernels

variable (c : Kernels)

def column (j : ℤ) : C(Point,ℂ) :=
  ⟨fun x => ∫ y, c (x,y) * mode j y ∂law,
    integral_continuous (c.continuous.mul ((fourier j).continuous.comp continuous_snd))⟩

lemma row_energy (x : Point) :
    HasSum (fun j => ‖column c j x‖^2) (∫ y, ‖c (x,y)‖^2 ∂law) := by
  let f : C(Point,ℂ) := ⟨fun y => conj (c (x,y)),by fun_prop⟩
  have h : ‖ContinuousMap.toLp 2 law ℂ f‖^2 = ∫ y, ‖c (x,y)‖^2 ∂law := by
    rw [toLp_norm]
    simp [f]
  rw [← h]
  refine (parseval _).congr_fun ?_
  intro j
  rw [norm_inner_symm,mode_basis,ContinuousMap.inner_toLp]
  simp only [f,ContinuousMap.coe_mk,starRingEnd_self_apply]
  simp only [column,ContinuousMap.coe_mk,mode,mul_comm]

lemma energy :
    HasSum (fun j => ‖ContinuousMap.toLp 2 law ℂ (column c j)‖^2)
      (∫ x, ∫ y, ‖c (x,y)‖^2 ∂law ∂law) := by
  let F := fun j x => ‖column c j x‖^2
  have hi : Integrable (fun x => ∫ y, ‖c (x,y)‖^2 ∂law) law :=
    ((c.continuous.norm.pow 2).integrable_of_hasCompactSupport (μ:=law.prod law)
      (HasCompactSupport.of_compactSpace _)).integral_prod_left
  simp only [toLp_norm]
  refine hasSum_integral_of_dominated_convergence F
    (fun i => ((column c i).continuous.norm.pow 2).aestronglyMeasurable)
    (fun i => Filter.Eventually.of_forall fun x => ?_)
    (Filter.Eventually.of_forall fun x => (row_energy c x).summable) ?_
    (Filter.Eventually.of_forall fun x => row_energy c x)
  · exact (Real.norm_of_nonneg (sq_nonneg _)).le
  exact hi.congr (Filter.Eventually.of_forall fun x => (row_energy c x).tsum_eq.symm)

def columns : Columns :=
  ⟨fun j => ContinuousMap.toLp 2 law ℂ (column c j),square_summable (energy c).summable⟩

lemma norm_sq : ‖columns c‖^2 = ∫ x, ∫ y, ‖c (x,y)‖^2 ∂law ∂law :=
  (Columns.sum_norm (columns c)).unique (energy c)

lemma matrix (i j : ℤ) : ⟪basis i,ideal.op (columns c) (basis j)⟫_ℂ = entry c i j := by
  rw [ideal_basis,mode_basis]
  change ⟪ContinuousMap.toLp 2 law ℂ (fourier i),
    ContinuousMap.toLp 2 law ℂ (column c j)⟫_ℂ = _
  rw [ContinuousMap.inner_toLp,entry]
  apply integral_congr_ae
  filter_upwards with x
  rw [show column c j x = (∫ y, c (x,y) * mode j y ∂law) from rfl,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with y
  unfold mode
  ring

end Kernels

end Kpz.Profile.UniformColour.Certificate.Square.Circle
