module

public import Quench.Thermal.Fourier

/-!
# The equilibrium cylinder is determined by the samples

It suffices to assume absolute integrability, the two reflections,
and continuity away from the zero-separation line. No regularity
on that line is used or recovered.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Real

namespace Quench.Thermal

structure RegularCylinder (C : ℝ → ℝ → ℝ) : Prop where
  integrable : Integrable (Function.uncurry C) (volume.prod circle)
  continuous : ∀ r, r ≠ 0 → ∀ θ, ContinuousAt (Function.uncurry C) (r,θ)
  spatial : ∀ r, C (-r) = C r
  temporal : ∀ r, r ≠ 0 → ∀ θ, C r (2*π-θ) = C r θ

def Agree (C D : ℝ → ℝ → ℝ) : Prop :=
  ∀ r, r ≠ 0 → EqOn (C r) (D r) (Ioc 0 (2*π))

variable {C D : ℝ → ℝ → ℝ} {r x : ℝ}

theorem normalized_regular (hx : 0 < x) (hx' : x < 1) : RegularCylinder (normalized x) := by
  refine ⟨normalized_integrable hx hx',fun r hr θ => ?_,fun r => ?_,fun r _ θ => ?_⟩
  · have hp : 0 < 2*(cosh r - cos θ) := by
      simpa only [cosh_abs] using cylinder_gap (abs_pos.mpr hr) θ
    exact ((show ContinuousAt (fun p : ℝ × ℝ => 2*(cosh p.1 - cos p.2)) (r,θ) by
      fun_prop).rpow_const (Or.inl hp.ne')).div_const _
  · ext1 θ
    simp only [normalized,cylinder,cosh_neg]
  · simp only [normalized,cylinder,cos_two_pi_sub]

theorem RegularCylinder.section_continuous (hc : RegularCylinder C) (hr : r ≠ 0) :
    Continuous (C r) := by
  apply continuous_iff_continuousAt.mpr
  intro θ
  exact (hc.continuous r hr θ).comp (f := fun θ => (r,θ)) (by fun_prop)

theorem RegularCylinder.section_integrable (hc : RegularCylinder C) (hr : r ≠ 0) (m : ℕ) :
    Integrable (fun θ => C r θ * cos (m*θ)) circle := by
  rw [circle]
  exact (((hc.section_continuous hr).mul (show Continuous (fun θ => cos (m*θ)) by
    fun_prop)).intervalIntegrable 0 (2*π)).1

theorem RegularCylinder.coefficient_continuous (hc : RegularCylinder C) (hr : r ≠ 0) (m : ℕ) :
    ContinuousAt (fun r => coefficient (C r) m) r := by
  obtain ⟨K,hK,hk,hn⟩ := exists_compact_subset (isOpen_ne_fun continuous_id' continuous_const)
    (show r ∈ {t : ℝ | t ≠ 0} from hr)
  let F (p : ℝ × ℝ) := C p.1 p.2 * cos (m*p.2)
  have hF (s) (hs : s ≠ 0) (θ) : ContinuousAt F (s,θ) :=
    (hc.continuous s hs θ).mul (show ContinuousAt (fun p : ℝ × ℝ => cos (m*p.2)) (s,θ) by
      fun_prop)
  obtain ⟨B,hB⟩ := (hK.prod (isCompact_Icc (a := 0) (b := 2*π))).exists_bound_of_continuousOn
    (f := F) (fun p hp => (hF p.1 (hn hp.1) p.2).continuousWithinAt)
  have he : ∀ᶠ s in 𝓝 r, s ∈ K := mem_interior_iff_mem_nhds.mp hk
  refine continuousAt_of_dominated (F := fun s θ => F (s,θ))
    (he.mono fun s hs => (hc.section_integrable (hn hs) m).aestronglyMeasurable)
    (he.mono fun s hs => ?_) (integrable_const B) (ae_of_all _ fun θ => ?_)
  · filter_upwards [show ∀ᵐ θ ∂circle, θ ∈ Ioc 0 (2*π) from ae_restrict_mem measurableSet_Ioc]
      with θ hθ
    exact hB (s,θ) ⟨hs,Ioc_subset_Icc_self hθ⟩
  · exact (hF r hr θ).comp (f := fun s => (s,θ)) (by fun_prop)

theorem RegularCylinder.coefficient_integrable (hc : RegularCylinder C) (m : ℕ) :
    Integrable (fun r => coefficient (C r) m) :=
  (hc.integrable.mul_bdd
    (show AEStronglyMeasurable (fun p : ℝ × ℝ => cos (m*p.2)) (volume.prod circle) by fun_prop)
    (ae_of_all _ fun _ => abs_cos_le_one _)).integral_prod_left

theorem RegularCylinder.sample_integrable (hc : RegularCylinder C) (κ : ℝ) (m : ℕ) :
    Integrable (fun r => cos (κ*r) * coefficient (C r) m) :=
  (hc.coefficient_integrable m).bdd_mul (by fun_prop) (ae_of_all _ fun _ => abs_cos_le_one _)

theorem RegularCylinder.coefficient_eq (hc : RegularCylinder C) (hd : RegularCylinder D)
    (he : sample C = sample D) (hr : r ≠ 0) (m : ℕ) :
    coefficient (C r) m = coefficient (D r) m := by
  apply sub_eq_zero.mp
  refine cosine_zero_ext (f := fun t => coefficient (C t) m - coefficient (D t) m)
    ((hc.coefficient_integrable m).sub (hd.coefficient_integrable m))
    (fun t => by rw [hc.spatial,hd.spatial]) (fun κ => ?_)
    ((hc.coefficient_continuous hr m).sub (hd.coefficient_continuous hr m))
  simp only [mul_sub]
  rw [integral_sub (hc.sample_integrable κ m) (hd.sample_integrable κ m)]
  exact sub_eq_zero.mpr (congrFun (congrFun he κ) m)

theorem RegularCylinder.ext (hc : RegularCylinder C) (hd : RegularCylinder D)
    (he : sample C = sample D) : Agree C D := by
  intro r hr θ hθ
  apply sub_eq_zero.mp
  refine coefficient_zero_ext (f := fun t => C r t - D r t)
    ((hc.section_continuous hr).sub (hd.section_continuous hr))
    (fun t => by rw [hc.temporal r hr,hd.temporal r hr]) (fun m => ?_) θ hθ
  simp only [coefficient,sub_mul]
  rw [integral_sub (hc.section_integrable hr m) (hd.section_integrable hr m)]
  exact sub_eq_zero.mpr (hc.coefficient_eq hd he hr m)

theorem Agree.sample_eq (he : Agree C D) : sample C = sample D := by
  funext κ m
  apply integral_congr_ae
  have hn : ∀ᵐ r : ℝ, r ≠ 0 := by rw [ae_iff];simp
  filter_upwards [hn] with r hr
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro θ hθ
  exact congrArg (· * cos (m*θ)) (he r hr hθ)

theorem sample_iff (hc : RegularCylinder C) (hd : RegularCylinder D) :
    sample C = sample D ↔ Agree C D :=
  ⟨hc.ext hd,Agree.sample_eq⟩

end Quench.Thermal
end
