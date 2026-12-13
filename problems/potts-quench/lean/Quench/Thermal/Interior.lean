module

public import Quench.Thermal.HarmonicLimit

/-!
# Harmonic uniqueness without regularity at the seam

For an integrable function on the circle its action on continuous
tests is a bounded linear functional. Trigonometric density fixes all
such tests. Smooth tests supported strictly inside the arc then recover
the function at every interior point of continuity.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Complex
open scoped Real

namespace Quench.Thermal

private abbrev CircleTest := C(AddCircle (2*π),ℂ)

variable {f : ℝ → ℝ}

private theorem circle_test_zero (hi : Integrable f circle) (hs : ∀ θ, f (2*π-θ) = f θ)
    (hz : ∀ m, coefficient f m = 0) (g : CircleTest) :
    (∫ θ, g θ * ↑(f θ) ∂circle) = 0 := by
  have _ : Fact (0 < 2*π) := ⟨by positivity⟩
  have hu (u : CircleTest) : Integrable (fun θ : ℝ => u θ * ↑(f θ)) circle := by
    refine (hi.ofReal (𝕜 := ℂ)).bdd_mul ?_ (ae_of_all _ fun θ => u.norm_coe_le_norm θ)
    exact (u.continuous.comp (AddCircle.continuous_mk' (2*π))).aestronglyMeasurable
  let L : CircleTest →ₗ[ℂ] ℂ :=
    { toFun := fun u => ∫ θ, u θ * ↑(f θ) ∂circle
      map_add' := fun u v => by
        simp only [ContinuousMap.add_apply,add_mul,integral_add (hu u) (hu v)]
      map_smul' := fun a u => by
        simp only [ContinuousMap.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc,
          integral_const_mul] }
  have hb (u : CircleTest) : ‖L u‖ ≤ (∫ θ, ‖f θ‖ ∂circle) * ‖u‖ := by
    change ‖(∫ θ : ℝ, u θ * ↑(f θ) ∂circle)‖ ≤ _
    rw [mul_comm _ ‖u‖,← integral_const_mul]
    refine norm_integral_le_of_norm_le (hi.norm.const_mul _) (ae_of_all _ fun θ => ?_)
    simp only [norm_mul,norm_real]
    exact mul_le_mul_of_nonneg_right (u.norm_coe_le_norm _) (norm_nonneg _)
  have hk : IsClosed (L.ker : Set CircleTest) := (L.mkContinuous _ hb).isClosed_ker
  have hf : Submodule.span ℂ (range (@fourier (2*π))) ≤ L.ker := by
    rw [Submodule.span_le]
    rintro _ ⟨n,rfl⟩
    change (∫ θ : ℝ, (@fourier (2*π) n) θ * ↑(f θ) ∂circle) = 0
    have he := integer_harmonic hi hs n
    rw [hz,ofReal_zero] at he
    refine Eq.trans ?_ he
    apply integral_congr_ae
    refine ae_of_all _ fun θ => ?_
    simp only [fourier_coe_apply]
    congr 2
    push_cast
    have hn : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
  have ht := Submodule.topologicalClosure_minimal _ hf hk
  rw [span_fourier_closure_eq_top] at ht
  exact ht (show g ∈ (⊤ : Submodule ℂ CircleTest) by simp)

theorem coefficient_zero_interior (hi : Integrable f circle)
    (hc : ContinuousOn f (Ioo 0 (2*π))) (hs : ∀ θ, f (2*π-θ) = f θ)
    (hz : ∀ m, coefficient f m = 0) :
    ∀ θ ∈ Ioo 0 (2*π), f θ = 0 := by
  have _ : Fact (0 < 2*π) := ⟨by positivity⟩
  have ha : ∀ᵐ θ : ℝ, θ ∈ Ioo 0 (2*π) → f θ = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hc.locallyIntegrableOn measurableSet_Ioo)
    intro g hg _ hp
    have hzero (θ : ℝ) (hθ : θ ∉ Ioo 0 (2*π)) : g θ = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hθ (hp h)
    have he : (↑(g 0):ℂ) = ↑(g (2*π)) := by rw [hzero 0 (by simp),hzero (2*π) (by simp)]
    let G : CircleTest := ⟨AddCircle.liftIoc (2*π) 0 (fun t => (g t:ℂ)),
      AddCircle.liftIoc_zero_continuous he (continuous_ofReal.comp hg.continuous).continuousOn⟩
    have ht := circle_test_zero hi hs hz G
    rw [← ofReal_eq_zero,← integral_complex_ofReal]
    refine Eq.trans ?_ ht
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc 0 (2*π))
      (fun t ht => by rw [hzero t (fun h => ht (Ioo_subset_Ioc_self h)),zero_smul,ofReal_zero])]
    refine setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
    have hG : G t = (g t : ℂ) := AddCircle.liftIoc_coe_apply (p := 2*π) (a := 0) (x := t)
      (f := fun s => (g s:ℂ)) (by simpa using ht)
    simp only [smul_eq_mul,ofReal_mul,hG]
  have h : EqOn f (fun _ => 0) (Ioo 0 (2*π)) := by
    refine Measure.eqOn_of_ae_eq (μ := volume) ?_ hc continuousOn_const
      (by rw [isOpen_Ioo.interior_eq];exact subset_closure)
    filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae ha] with t ht hf
    exact hf ht
  exact fun _ ht => h ht

end Quench.Thermal
end
