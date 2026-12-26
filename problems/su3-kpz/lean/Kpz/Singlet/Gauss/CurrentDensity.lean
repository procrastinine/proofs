import Kpz.Singlet.Gauss.Lorentz
import Kpz.Singlet.Gauss.SpatialMoments
import Kpz.Transport.BondCurrent
import Kpz.Transport.Tauberian

/-!
# The current measure at low frequency

For the singlet-projector chains with `d ≥ 3` and every Noether charge (thm:singlet-spectral (iii)):

* `singlet_second_moment`: `X₂(t)/|t| → 2𝒟`;
* `singlet_second_moment_eq`: `X₂(t) = ∫ 2(1 - cos ωt)/ω² dI_0(ω)`;
* `singlet_current_density`: `I_0([ah, bh])/h → 𝒟(b - a)/π` as `h ↓ 0` for all `a ≤ b`;
* `singlet_current_atom`: `I_0({0}) = 0`.

So the current measure at zero wavevector has the density `𝒟/π` at frequency zero.
-/

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory Kpz.Setting Kpz.Rows Kpz.TraceState Matrix Set
open Kpz.ZeroMomentum Kpz.Transport
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace Kpz.Singlet

variable {d : ℕ} [NeZero d]

lemma integral_abs_rpow_two_gaussian : ∫ x, |x| ^ (2 : ℝ) ∂(gaussianReal 0 1) = 1 := by
  have h := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (by fun_prop)] at h
  simp only [id, integral_id_gaussianReal, sub_zero, NNReal.coe_one] at h
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [Real.rpow_two, sq_abs]

/-- `X₂(t)/|t| → 2𝒟`. -/
theorem singlet_second_moment (hd : 3 ≤ d) {J X : Matrix (Fin d) (Fin d) ℂ} (hX : IsCharge J X) :
    Tendsto (fun t => (∑' x : ℤ, (x : ℝ) ^ 2 * (sBond J).ct X t x) / |t|) (cocompact ℝ) (𝓝 (2 * diffCoef hd)) := by
  have h := singlet_spatial_moment hd hX two_pos
  rw [integral_abs_rpow_two_gaussian, mul_one, div_self two_ne_zero, Real.rpow_one] at h
  refine h.congr fun t => ?_
  rw [Real.rpow_one]
  congr 1
  refine tsum_congr fun x => ?_
  rw [Real.rpow_two, sq_abs]

/-- The charge correlation is even in the position. -/
lemma IsCharge.ct_even {J X : Matrix (Fin d) (Fin d) ℂ} (hX : IsCharge J X) (t : ℝ) (x : ℤ) :
    (sBond J).ct X t (-x) = (sBond J).ct X t x :=
  singlet_ct_neg hX.unitary hX.herm hX.ne_zero hX.skew t x

/-- The current of a Noether charge is not zero. -/
lemma singlet_iota_pos (hd : 3 ≤ d) {J X : Matrix (Fin d) (Fin d) ℂ} (hX : IsCharge J X) :
    0 < (sBond J).iota X := by
  by_contra hι
  have h0 : ∀ k, (sBond J).Ik X k = 0 := fun k => by
    rw [← Measure.measure_univ_eq_zero, Bond.Ik_univ _ hX.conserves hX.herm hX.ne_zero k]
    exact ENNReal.ofReal_eq_zero.2 (not_lt.1 hι)
  have h1 : ∀ t : ℝ, ∑' x : ℤ, (x : ℝ) ^ 2 * (sBond J).ct X t x = 0 := fun t => by
    have := ((sBond J).chainData hX.conserves hX.herm hX.ne_zero hX.traceless).second_eq t (by
      simp only [h0]; exact tendsto_const_nhds)
    rw [this, h0, integral_zero_measure]
  have h2 := singlet_second_moment hd hX
  simp only [h1, zero_div] at h2
  have := tendsto_nhds_unique h2 tendsto_const_nhds
  linarith [diffCoef_pos hd]

/-- `X₂(t) = ∫ κ_t dI_0` (thm:singlet-spectral (iii)). -/
theorem singlet_second_moment_eq (hd : 3 ≤ d) {J X : Matrix (Fin d) (Fin d) ℂ} (hX : IsCharge J X) (t : ℝ) :
    ∑' x : ℤ, (x : ℝ) ^ 2 * (sBond J).ct X t x = ∫ ω, kernT t ω ∂((sBond J).Ik X 0) :=
  (sBond J).second_moment_eq hX.conserves hX.herm hX.ne_zero hX.traceless (singlet_iota_pos hd hX) t

instance (J X : Matrix (Fin d) (Fin d) ℂ) (k : ℝ) : IsFiniteMeasure ((sBond J).Ik X k) := by
  unfold Bond.Ik; infer_instance

/-- The current measure at zero wavevector is symmetric. -/
lemma singlet_current_symm (hd : 3 ≤ d) {J X : Matrix (Fin d) (Fin d) ℂ} (hX : IsCharge J X) :
    ((sBond J).Ik X 0).map (fun ω => -ω) = (sBond J).Ik X 0 := by
  -- the frequency measures are symmetric
  have hS : ∀ k, ((sBond J).Sk X k).map (fun ω => -ω) = (sBond J).Sk X k := fun k => by
    have := (sBond J).Sk_prob hX.herm hX.ne_zero hX.traceless k
    refine map_neg_eq_of_sin fun s => ?_
    have h1 := Bond.charFun_Sk_of_even hX.herm hX.ne_zero hX.traceless k (t := s) (hX.ct_even s)
    rw [← im_charFun, h1, Complex.ofReal_im]
  -- hence the sine transform of the current measure vanishes for `D_k ≠ 0`
  have hI : ∀ s k, Dk k ≠ 0 → ∫ ω, Real.sin (s * ω) ∂((sBond J).Ik X k) = 0 := fun s k hk => by
    have hw := (sBond J).Sk_ward hX.conserves hX.herm hX.ne_zero hX.traceless k
    have h1 : ∫ ω, Real.sin (s * ω) ∂(((sBond J).Sk X k).withDensity fun ω => ENNReal.ofReal (ω ^ 2)) =
        ∫ ω, ω ^ 2 * Real.sin (s * ω) ∂((sBond J).Sk X k) := by
      rw [integral_withDensity_eq_integral_toReal_smul
        (show Measurable fun ω : ℝ => ENNReal.ofReal (ω ^ 2) from ENNReal.measurable_ofReal.comp (by fun_prop))
        (ae_of_all _ fun ω => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only [smul_eq_mul]
      rw [ENNReal.toReal_ofReal (sq_nonneg ω)]
    rw [integral_odd_eq_zero (hS k) (by fun_prop) fun y => by rw [mul_neg, Real.sin_neg]; ring, hw,
      integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero 2 hk)
  refine map_neg_eq_of_sin fun s => ?_
  let g : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun ω => Real.sin (s * ω)) (by fun_prop) 1 fun ω => Real.abs_sin_le_one _
  have h1 := ((sBond J).continuous_integral_Ik hX.conserves hX.herm hX.ne_zero (singlet_iota_pos hd hX) g).tendsto 0
    |>.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have h2 : Tendsto (fun k => ∫ ω, g ω ∂((sBond J).Ik X k)) (𝓝[≠] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Kpz.Transport.Scalar.Dk_tendsto_pos.eventually self_mem_nhdsWithin] with k hk
    exact (hI s k (ne_of_gt hk)).symm
  exact tendsto_nhds_unique h1 h2

/-- **The current measure at low frequency** (thm:singlet-spectral (iii)): `I_0([ah, bh])/h → 𝒟(b - a)/π` as `h ↓ 0`
for all `a ≤ b`. -/
theorem singlet_current_density (hd : 3 ≤ d) {J X : Matrix (Fin d) (Fin d) ℂ} (hX : IsCharge J X) {a b : ℝ}
    (hab : a ≤ b) :
    Tendsto (fun h => ((sBond J).Ik X 0).real (Icc (a * h) (b * h)) / h) (𝓝[>] 0)
      (𝓝 (diffCoef hd * (b - a) / Real.pi)) := by
  have hlim : Tendsto (fun t => (∫ ω, kernT t ω ∂((sBond J).Ik X 0)) / t) atTop (𝓝 (2 * diffCoef hd)) := by
    refine ((singlet_second_moment hd hX).mono_left atTop_le_cocompact).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [singlet_second_moment_eq hd hX, abs_of_pos ht]
  have h := tendsto_density_of_kernT (singlet_current_symm hd hX) (mul_pos two_pos (diffCoef_pos hd)) hlim hab
  convert h using 2
  field_simp

/-- `I_0({0}) = 0` (thm:singlet-spectral (iii)). -/
theorem singlet_current_atom (hd : 3 ≤ d) {J X : Matrix (Fin d) (Fin d) ℂ} (hX : IsCharge J X) :
    (sBond J).Ik X 0 {0} = 0 := by
  have h1 := singlet_current_density hd hX (a := -1) (b := 1) (by norm_num)
  have hid : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h2 := h1.mul hid
  rw [mul_zero] at h2
  have h3 : ((sBond J).Ik X 0).real {0} ≤ 0 := by
    refine ge_of_tendsto h2 ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh' : (0 : ℝ) < h := hh
    rw [div_mul_cancel₀ _ hh'.ne']
    refine measureReal_mono ?_
    rw [singleton_subset_iff]
    constructor <;> linarith
  exact (measureReal_eq_zero_iff).1 (le_antisymm h3 measureReal_nonneg)

end Kpz.Singlet
