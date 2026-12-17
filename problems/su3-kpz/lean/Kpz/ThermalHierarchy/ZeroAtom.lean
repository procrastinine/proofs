import Kpz.ThermalHierarchy.SecondMoment

/-!
# A conserved quantity gives a second moment bound on the infinite chain

The current on a ring has a zero frequency atom whenever it overlaps a
conserved vector. If its correlation approximates the correlation on
the line for the duration of the measurement, the atom gives a lower
bound on the change of the spatial moment. The comparison only needs a
one-sided bound.
-/

noncomputable section

open MeasureTheory Filter Kpz.ZeroMomentum
open scoped InnerProductSpace

namespace Kpz.Inputs.SpecRes

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : ℝ → H →L[ℂ] H} {P : Set ℝ → H →L[ℂ] H}
    (S : SpecRes U P) {w : H}
include S

theorem fixed_zero (hw : ∀ t, U t w = w) : P {0} w = w := by
  have : IsFiniteMeasure (ENNReal.ofReal (‖w‖^2) • Measure.dirac (0:ℝ)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  have he : (ENNReal.ofReal (‖w‖^2) • Measure.dirac (0:ℝ)) = S.sm w := by
    refine S.sm_eq_of_charFun w _ fun t => ?_
    rw [Fibre.charFun_smul',charFun_dirac,hw,inner_self_eq_norm_sq_to_K,
      ENNReal.toReal_ofReal (sq_nonneg _)]
    simp
  have hm : ‖P {0} w‖^2 = ‖w‖^2 := by
    rw [← S.sm_real w (measurableSet_singleton _), ← he,Measure.real]
    simp
  have hn : ‖P {0} w‖ = ‖w‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hm
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  have hx : (⟪w, P {0} w⟫_ℂ).re = ‖w‖^2 := by
    rw [← S.inner_proj (measurableSet_singleton _),inner_self_eq_norm_sq_to_K,hn]
    norm_cast
  rw [Fibre.norm_sub_sq_of_norm_eq hn,hx,sub_self]

/-- A finite volume Mazur bound, including its atom. -/
theorem conserved_mass (hw : ∀ t, U t w = w) (j : H) :
    ‖⟪w,j⟫_ℂ‖^2 ≤ ‖w‖^2 * (S.sm j).real {0} := by
  have he : ⟪w,j⟫_ℂ = ⟪w,P {0} j⟫_ℂ := by
    rw [← S.inner_proj_left (measurableSet_singleton _), S.fixed_zero hw]
  rw [he,S.sm_real j (measurableSet_singleton _), ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _

end Kpz.Inputs.SpecRes

namespace Kpz.ThermalHierarchy

theorem atom_le_integral (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    μ.real {0} * t^2 ≤ ∫ ω, kernT t ω ∂μ := by
  have h : (∫ ω in ({0} : Set ℝ), kernT t ω ∂μ) ≤ ∫ ω, kernT t ω ∂μ :=
    setIntegral_le_integral (BoundedContinuousFunction.integrable μ (kernB t))
      (ae_of_all _ fun ω => kernT_nonneg t ω)
  rw [integral_singleton,smul_eq_mul] at h
  simpa only [kernT,ite_true] using h

/-- Loss in the triangle integral if the finite system overestimates
the infinite-volume correlation by at most ε. -/
theorem compare_triangle {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {t ε : ℝ} (ht : 0 ≤ t) (hb : ∀ s ∈ Set.Icc 0 t, f s ≤ g s + ε) :
    (2 * ∫ s in (0:ℝ)..t, (t-s)*f s) ≤
      (2 * ∫ s in (0:ℝ)..t, (t-s)*g s) + t^2 * ε := by
  have h₁ : IntervalIntegrable (fun s => (t-s)*g s) volume 0 t :=
    ((continuous_const.sub continuous_id).mul hg).intervalIntegrable ..
  have h₂ : IntervalIntegrable (fun s => (t-s)*ε) volume 0 t :=
    ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable ..
  have h := intervalIntegral.integral_mono_on ht
    (((continuous_const.sub continuous_id).mul hf).intervalIntegrable ..)
    (h₁.add h₂) (fun s hs => by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (hb s hs) (sub_nonneg.mpr hs.2))
  rw [intervalIntegral.integral_add h₁ h₂,intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub (f := fun _ : ℝ => t) (g := fun x : ℝ => x) intervalIntegrable_const (continuous_id.intervalIntegrable ..),
      intervalIntegral.integral_const, smul_eq_mul, integral_id] at h
  change (∫ s in (0:ℝ)..t, (t-s)*f s) ≤ _ at h
  linarith

end Kpz.ThermalHierarchy

namespace Kpz.ThermalHierarchy

open Kpz.ThermalTransport

variable {H F : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {E : Equilibrium H} (A : Charge E)
    {U : ℝ → F →L[ℂ] F} {w j : F}

theorem compare_atom (hU : Inputs.UGroup U)
    (hw : ∀ s, U s w = w) {a B t ε : ℝ}
    (ha : a ≤ ‖⟪w,j⟫_ℂ‖^2) (hB : 0 < B) (hn : ‖w‖^2 ≤ B)
    (ht : 0 ≤ t)
    (hcomp : ∀ s ∈ Set.Icc 0 t, (⟪j,U s j⟫_ℂ).re ≤ (E.phi A.j A.j 0 s).re + ε) :
    (a / B - ε) * t^2 ≤ A.correlation.moment 2 t * A.correlation.χ := by
  obtain ⟨P,S⟩ := Inputs.spectral U hU
  have hμ : a / B ≤ (S.sm j).real {0} := by
    rw [div_le_iff₀ hB,mul_comm]
    exact (ha.trans (S.conserved_mass hw j)).trans
      (mul_le_mul_of_nonneg_right hn measureReal_nonneg)
  have hatom := (mul_le_mul_of_nonneg_right hμ (sq_nonneg t)).trans
    (atom_le_integral (S.sm j) t)
  rw [Transport.integral_kernT_eq_triangular _ _ ht] at hatom
  have htime : Continuous (fun s => (E.phi A.j A.j 0 s).re) := by
    simp_rw [← E.transform A.current]
    exact (Complex.continuous_re.comp continuous_charFun)
  have h := hatom.trans (compare_triangle (ε := ε) (f := fun s => (charFun (S.sm j) s).re)
    (Complex.continuous_re.comp continuous_charFun) htime ht (fun s hs => by
    rw [S.charFun_sm]
    exact hcomp s hs))
  rw [A.second_triangular ht,div_mul_cancel₀ _ A.correlation.χ_pos.ne']
  linarith

end Kpz.ThermalHierarchy
