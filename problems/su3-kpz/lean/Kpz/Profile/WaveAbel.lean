import Kpz.Profile.WaveOrthogonality

/-!
# Fourier coefficients of a row amplitude

Abel regularization gives every coefficient before taking a boundary
value. As the Abel parameter tends to one, the wave-packet compression
is uniformly bounded by the operator norm. Dominated convergence
therefore gives every coefficient of the limiting fibre amplitude,
without requiring summability of the original correlations.
-/
noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


variable {M : Hs d →L[ℂ] Hs d} {r : ℝ} {a b : Kf d}

def abelSum (M : Hs d →L[ℂ] Hs d) (a b : Kf d) (r k : ℝ) : ℂ :=
  ∑' j : ℤ, (r:ℂ)^j.natAbs *
    (Fibre.ph k (-j) * ⟪(a:Hs d),M (Sh j (b:Hs d))⟫_ℂ)

lemma abelSum_eq (h : ShComm M) (hr : 0 ≤ r) (hr' : r < 1)
    (a b : Kf d) (k : ℝ) : abelSum M a b r k = wf M k a b r :=
  (hasSum_abel h k hr hr' a b).tsum_eq

lemma abel_converges {k : ℝ} (h : Fibred k M) (a b : Kf d) :
    Tendsto (fun r : ℝ => abelSum M a b r k) (𝓝[<] 1)
      (𝓝 ⟪a,fibOp M k b⟫_ℂ) := by
  refine ((hasFib_self k a.2).tendsto_inner (h.hasFib b)).congr' ?_
  filter_upwards [ev_unit] with r hr
  rw [abelSum_eq h.1 hr.1.le hr.2,wf,h.1.Jz k hr.1.le hr.2]

lemma abel_measurable {Y : Type*} [MeasurableSpace Y]
    {B : Y → Hs d →L[ℂ] Hs d} {k : Y → ℝ}
    (a b : Kf d) (hB : ∀ v, StronglyMeasurable fun y => B y v)
    (hk : Measurable k) (r : ℝ) :
    Measurable fun y => abelSum (B y) a b r (k y) := by
  apply Measurable.tsum
  intro j
  refine measurable_const.mul (((Fibre.continuous_ph _).measurable.comp hk).mul ?_)
  exact (stronglyMeasurable_const.inner (hB (Sh j (b:Hs d)))).measurable

lemma fibre_measurable {Y : Type*} [MeasurableSpace Y]
    {B : Y → Hs d →L[ℂ] Hs d} {k : Y → ℝ}
    (a b : Kf d) (hB : ∀ v, StronglyMeasurable fun y => B y v)
    (hk : Measurable k) (hf : ∀ y, Fibred (k y) (B y)) :
    Measurable fun y => ⟪a,fibOp (B y) (k y) b⟫_ℂ := by
  exact measurable_of_tendsto_metrizable' (𝓝[<] (1:ℝ))
    (abel_measurable a b hB hk) (tendsto_pi_nhds.mpr fun y => abel_converges (hf y) a b)

lemma abel_coefficient (a b : Kf d) (hr : 0 ≤ r) (hr' : r < 1) (m : ℤ) :
    (∫ k, Fibre.ph k m * abelSum M a b r k ∂brillouin) =
      (r:ℂ)^m.natAbs * ⟪(a:Hs d),M (Sh m (b:Hs d))⟫_ℂ := by
  let c (j : ℤ) := ⟪(a:Hs d),M (Sh j (b:Hs d))⟫_ℂ
  let f (j : ℤ) (k : ℝ) :=
    (r:ℂ)^j.natAbs * c j * (Fibre.ph k m * Fibre.ph k (-j))
  have e (k : ℝ) : Fibre.ph k m * abelSum M a b r k = ∑' j : ℤ, f j k := by
    unfold abelSum
    rw [← tsum_mul_left]
    exact tsum_congr fun j => by dsimp only [f,c]; ring
  have hb (j : ℤ) : ‖c j‖ ≤ ‖a‖ * (‖M‖ * ‖b‖) := by
    apply (norm_inner_le_norm _ _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (M.le_opNorm _).trans_eq (by rw [LinearIsometryEquiv.norm_map]; rfl)
  have hn (j : ℤ) (k : ℝ) : ‖f j k‖ = r^j.natAbs * ‖c j‖ := by
    simp only [f,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg hr,Fibre.norm_ph,mul_one]
  have hi (j : ℤ) : Integrable (f j) brillouin := by
    have hm : Measurable (f j) := measurable_const.mul
      ((Fibre.continuous_ph m).measurable.mul (Fibre.continuous_ph (-j)).measurable)
    exact (integrable_const _).mono' hm.aestronglyMeasurable
      (.of_forall fun k => (hn j k).le)
  have hs : Summable (fun j : ℤ => ∫ k, ‖f j k‖ ∂brillouin) := by
    have hgeo : Summable (fun j : ℤ => r^j.natAbs) :=
      Summable.of_nat_of_neg (by simpa using summable_geometric_of_lt_one hr hr')
        (by simpa using summable_geometric_of_lt_one hr hr')
    simp only [hn,integral_const,probReal_univ,one_smul]
    exact Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun j => mul_le_mul_of_nonneg_left (hb j) (by positivity))
      (hgeo.mul_right (‖a‖ * (‖M‖ * ‖b‖)))
  simp_rw [e]
  rw [← integral_tsum_of_summable_integral_norm hi hs,tsum_eq_single m]
  · simp [f,integral_const_mul,brillouin_orthogonal,c]
  intro j hj
  simp [f,integral_const_mul,brillouin_orthogonal,hj]

theorem fibre_coefficient (a b : Kf d) (hf : ∀ k, Fibred k M) (m : ℤ) :
    (∫ k, Fibre.ph k m * ⟪a,fibOp M k b⟫_ℂ ∂brillouin) =
      ⟪(a:Hs d),M (Sh m (b:Hs d))⟫_ℂ := by
  let f (r k : ℝ) := Fibre.ph k m * abelSum M a b r k
  have h := tendsto_integral_filter_of_dominated_convergence (F := f)
    (f := fun k => Fibre.ph k m * ⟪a,fibOp M k b⟫_ℂ) (μ := brillouin) (l := 𝓝[<] 1)
    (fun _ => ‖M‖ * ‖(a:Hs d)‖ * ‖(b:Hs d)‖)
    (Filter.Eventually.of_forall fun r =>
      ((Fibre.continuous_ph m).measurable.mul
        (abel_measurable (B := fun _ => M) a b
          (fun _ => stronglyMeasurable_const) measurable_id r)).aestronglyMeasurable)
    (show ∀ᶠ r in 𝓝[<] (1:ℝ), ∀ᵐ k ∂brillouin,
        ‖f r k‖ ≤ ‖M‖ * ‖(a:Hs d)‖ * ‖(b:Hs d)‖ from by
      filter_upwards [ev_unit] with r hr
      filter_upwards with k
      dsimp only [f]
      rw [norm_mul,Fibre.norm_ph,one_mul,abelSum_eq (hf k).1 hr.1.le hr.2]
      exact norm_wf_le M k a.2 b.2 hr.1.le hr.2)
    (integrable_const _)
    (Filter.Eventually.of_forall fun k => (abel_converges (hf k) a b).const_mul _)
  have hc : Tendsto (fun r : ℝ => (r:ℂ)^m.natAbs * ⟪(a:Hs d),M (Sh m (b:Hs d))⟫_ℂ)
      (𝓝[<] 1) (𝓝 ⟪(a:Hs d),M (Sh m (b:Hs d))⟫_ℂ) := by
    simpa using (((Complex.continuous_ofReal.pow m.natAbs).continuousWithinAt
      (x := 1) (s := Iio 1)).tendsto.mul_const ⟪(a:Hs d),M (Sh m (b:Hs d))⟫_ℂ)
  apply tendsto_nhds_unique h
  refine hc.congr' ?_
  filter_upwards [ev_unit] with r hr
  exact (abel_coefficient a b hr.1.le hr.2 m).symm

end Kpz.Profile.Cut
