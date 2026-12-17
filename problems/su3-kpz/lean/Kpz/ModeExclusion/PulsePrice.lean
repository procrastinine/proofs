import Kpz.ModeExclusion.PulseRate

/-!
# From the scalar spectral measure to the price of a spin vector

Each spin coordinate is allowed to use a different joint spectrum.
The common sample law is on lists of physical marks, so the scalar
estimate can be summed after integration.
-/
noncomputable section

open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell Kpz.Profile.Gauge
open scoped ProbabilityTheory NNReal ComplexConjugate

open scoped InnerProductSpace
open Finset
namespace Kpz.ModeExclusion.Quantum

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
    {f g : ℝ × Ω → ℂ} {N x y t a : ℝ}
variable {d n : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {ε η K H L δ u v A : ℝ}
  {C : Cutoff} {B : ℝ} {hb : UniformBounds C d B}
  {J : JointRows hS q Q κ}
variable {D : ChargeSpectrum Q κ} {w z : Hs d} {c : ℂ}
    {T R : Hs d →L[ℂ] Hs d} {h : ℝ × Ω → ℂ}
open Poisson
variable {X : Type} {i : Fin n} {idx : X → RowIndex d × Bool}
    {v₀ : X → ℝ} {active : Set X}
variable [MeasurableSpace X] {r : ℝ≥0} {ν : Measure X} [IsProbabilityMeasure ν]
    {F : ℝ × Ω → X → ℂ} {m j : ℕ}

def Collection.coordinate (F : Collection X S) (k : ℕ) (N : ℝ) (i : Fin n) (b : Sample X) :=
  ‖spread k (F.spin (rows b.1 b.2) i)‖^2/N^2

def Collection.SpinBound (F : Collection X S) (ν : Measure X) [IsProbabilityMeasure ν]
    (k : ℕ) (N : ℝ) (r : ℝ≥0) (i : Fin n) (b : ℝ) : Prop :=
  Integrable (F.coordinate k N i) (sampleLaw r ν) ∧
    (∫ a, F.coordinate k N i a ∂sampleLaw r ν) ≤ b

variable {L₁ : Collection X S} {k : ℕ}

omit [MeasurableSpace X] in
lemma price_sum (F : Collection X S) (k : ℕ) (b : Sample X) (N : ℝ) :
    price k N (F.spin (rows b.1 b.2)) ≤
      (2*n:ℝ)^2 * ∑ i, F.coordinate k N i b := by
  let u := field k (2*((n:ℂ)/N)) (F.spin (rows b.1 b.2))
  let A := (2*n:ℝ)^2 * ∑ i, F.coordinate k N i b
  have h0 (i : Fin n) : 0 ≤ F.coordinate k N i b := by unfold Collection.coordinate; positivity
  have h₁ (i : Fin n) : ‖u i‖^2 ≤ A := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (single_le_sum (s:=univ) (f:=fun i => F.coordinate k N i b)
        (fun i _ => h0 i) (mem_univ i)) (sq_nonneg (2*n:ℝ)))
    simp only [u,field,Collection.coordinate,norm_smul,norm_mul,norm_div,Complex.norm_natCast,
      Complex.norm_real,show ‖(2:ℂ)‖ = 2 by norm_num,Real.norm_eq_abs,mul_pow,div_pow,sq_abs]
    exact le_of_eq (by ring)
  have ha : 0 ≤ A := mul_nonneg (sq_nonneg _) (sum_nonneg fun i _ => h0 i)
  have h₂ : ‖u‖ ≤ √A := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    fun i => (Real.le_sqrt (norm_nonneg _) ha).mpr (h₁ i)
  exact (pow_le_pow_left₀ (norm_nonneg _) h₂ 2).trans_eq (Real.sq_sqrt ha)

theorem Collection.SpinBound.total (hm : L₁.MeasurableFields)
    (h : ∀ i, L₁.SpinBound ν k N r i B) :
    Poisson.cost ν (fun l => price k N (L₁.spin l)) r ≤ (2*n:ℝ)^2 * (n*B) := by
  let U := fun b : Sample X => price k N (L₁.spin (rows b.1 b.2))
  have hm' : Measurable U := measurable_from_prod_countable_right fun l =>
    (field_measurable (f:=fun x => L₁.spin (rows l x))
      (fun i => hm.cut_at i l) k (2*((n:ℂ)/N))).norm.measurable.pow_const 2
  have ha := integrable_finsetSum univ (fun i _ => (h i).1)
  have hU : Integrable U (sampleLaw r ν) :=
    (ha.const_mul ((2*n:ℝ)^2)).mono' hm'.aestronglyMeasurable (.of_forall fun b => by
      rw [Real.norm_of_nonneg (show 0 ≤ U b from sq_nonneg _)]
      exact price_sum L₁ k b N)
  change (∫ l, ∫ x, U (l,x) ∂Measure.infinitePi (fun _ : ℕ => ν) ∂poissonMeasure r) ≤ _
  rw [←integral_prod _ hU]
  refine (integral_mono hU (ha.const_mul ((2*n:ℝ)^2)) (fun b => price_sum L₁ k b N)).trans ?_
  rw [integral_const_mul,integral_finsetSum univ (fun i _ => (h i).1)]
  refine mul_le_mul_of_nonneg_left ((sum_le_sum (fun i _ => (h i).2)).trans_eq ?_) (sq_nonneg _)
  simp

omit [IsMarkovKernel κ] in
theorem spinBound_of_grid (J : JointRows hS (S.V.T i) Q κ)
    (hi : Measurable idx) (hv : Measurable v₀) (ha : MeasurableSet active)
    (hr : RowBound N H κ (J.field active idx v₀)) (hn : 0 < N)
    (r : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν] (m : ℕ) :
    (selected hS idx v₀ active).SpinBound ν m N r i
      (2*S.V.cT*weightedCost κ N (meshWeight m 1)
        (meanProduct r ν (J.field active idx v₀))) := by
  let L := selected hS idx v₀ active
  have hL := Collection.measurable_selected hS hi hv ha
  have hU : Measurable (L.coordinate m N i) :=
    measurable_from_prod_countable_right fun l =>
      (((spread_continuous d m).comp_stronglyMeasurable
        (hL.cut_at i l)).norm.measurable.pow_const 2).div_const _
  obtain ⟨hp,hp'⟩ := product_average hr hn r ν m 1
  have hs (b : Sample X) :
      L.coordinate m N i b ≤
        2*S.V.cT*meshPrice κ m 1 (productCost (J.field active idx v₀)) b/N^2 := by
    have hb := sample_grid J idx v₀ active b m 1
    rw [mul_one] at hb
    exact div_le_div_of_nonneg_right hb (sq_nonneg _)
  have hh := (hp.const_mul (2*S.V.cT)).div_const (N^2)
  have hI : Integrable (L.coordinate m N i) (sampleLaw r ν) := hh.mono'
    hU.aestronglyMeasurable (.of_forall fun b => by
      rw [Real.norm_of_nonneg (show 0 ≤ L.coordinate m N i b from div_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact hs b)
  refine ⟨hI,(integral_mono hI hh hs).trans_eq ?_⟩
  rw [integral_div,integral_const_mul,hp']
  field_simp

end Kpz.ModeExclusion.Quantum
