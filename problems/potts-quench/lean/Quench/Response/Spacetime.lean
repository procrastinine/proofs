module

public import Quench.Response.LatticeSamples

/-!
# Compact spacetime tests of the laboratory correlation

Taking the time transform first leaves a compactly supported function
of space. Its support is independent of the energy. We can therefore
sample it by the same estimate as the equal-time correlation.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Complex
open scoped ContDiff ComplexConjugate

namespace Quench

variable {ν : Measure Lab} {F : (ℝ × ℝ) → ℝ} {n : ℝ}

def timeSlice (F : (ℝ × ℝ) → ℝ) (E X : ℝ) :=
  ∫ T : ℝ, wave (-E) T * (F (X,T) : ℂ)

def spacetimePacket (F : (ℝ × ℝ) → ℝ) (q : Lab) := packetC (timeSlice F q.2) q.1

theorem time_support (hk : HasCompactSupport F) (X : ℝ) :
    HasCompactSupport (fun T => F (X,T)) := by
  refine HasCompactSupport.intro (hk.isCompact.image continuous_snd) (fun T hT => ?_)
  exact image_eq_zero_of_notMem_tsupport (fun h => hT ⟨(X,T),h,rfl⟩)

theorem timeSlice_continuous (hc : Continuous F) (hk : HasCompactSupport F) (E : ℝ) :
    Continuous (timeSlice F E) := by
  let φ := fun (X T : ℝ) => wave (-E) T * (F (X,T) : ℂ)
  have hφ : Continuous (Function.uncurry φ) := by unfold Function.uncurry φ wave; fun_prop
  have he (X : ℝ) : (∫ T in Prod.snd '' tsupport F, φ X T) = timeSlice F E X := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero ?_
    intro T hT
    have hz : F (X,T) = 0 := image_eq_zero_of_notMem_tsupport (fun h => hT ⟨(X,T),h,rfl⟩)
    simp [φ,hz]
  simpa only [he] using
    (continuous_parametric_integral_of_continuous (μ := volume) hφ (hk.isCompact.image continuous_snd))

theorem timeSlice_zero {X : ℝ} (hX : X ∉ Prod.fst '' tsupport F) (E : ℝ) :
    timeSlice F E X = 0 := by
  have hz (T : ℝ) : F (X,T) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hX ⟨(X,T),h,rfl⟩)
  simp [timeSlice,hz]

theorem labCorrelation_continuous [IsFiniteMeasure ν] :
    Continuous (Function.uncurry (labCorrelation ν)) := by
  let φ := fun (z : ℝ × ℝ) (q : Lab) => labWave q z.1 z.2
  exact continuous_of_dominated (F := φ) (bound := fun _ => (1:ℝ))
    (fun z => (labWave_integrable _ _).aestronglyMeasurable)
    (fun _ => ae_of_all _ fun _ => (norm_labWave _ _ _).le) (integrable_const _)
    (ae_of_all _ fun _ => by unfold φ labWave wave; fun_prop)

theorem timeSlice_fubini [IsFiniteMeasure ν] (hc : Continuous F) (hk : HasCompactSupport F)
    (X : ℝ) :
    Integrable (fun q => wave q.1 X * timeSlice F q.2 X) ν ∧
      (∫ q, wave q.1 X * timeSlice F q.2 X ∂ν) =
        ∫ T : ℝ, (F (X,T) : ℂ) * labCorrelation ν X T := by
  let φ := fun (q : Lab) T => (F (X,T) : ℂ) * labWave q X T
  have hφ : Continuous (Function.uncurry φ) := by
    unfold Function.uncurry φ labWave wave
    fun_prop
  have ht : Continuous (fun T => F (X,T)) := by fun_prop
  have hi := (ht.integrable_of_hasCompactSupport (μ := volume) (time_support hk X)).norm
  have hj : Integrable (Function.uncurry φ) (ν.prod volume) := by
    refine ((integrable_const (1:ℝ)).mul_prod hi).mono' hφ.aestronglyMeasurable ?_
    exact ae_of_all _ fun z => by simp [φ,Function.uncurry,norm_labWave]
  have he (q : Lab) : wave q.1 X * timeSlice F q.2 X = ∫ T, φ q T := by
    rw [timeSlice, ← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun T => ?_
    dsimp only [φ,labWave]
    ring
  simp only [he]
  exact ⟨hj.integral_prod_left, (integral_integral_swap hj).trans
    (by simp only [φ,integral_const_mul,labCorrelation])⟩

def sampledCorrelation (ν : Measure Lab) (n : ℝ) (F : (ℝ × ℝ) → ℝ) :=
  latticeSum n (fun X => ∫ T : ℝ, (F (X,T) : ℂ) * labCorrelation ν X T)

def sampledResponse (ν : Measure Lab) (n : ℝ) (F : (ℝ × ℝ) → ℝ) :=
  latticeSum n (fun X => ∫ T : ℝ, (F (X,T) : ℂ) * labResponse ν X T)

theorem sampledResponse_eq [IsFiniteMeasure ν] (hn : 0 < n) (hc : Continuous F)
    (hk : HasCompactSupport F) :
    sampledResponse ν n F =
      I * (sampledCorrelation ν n F - conj (sampledCorrelation ν n F)) := by
  let f := fun (X T : ℝ) => (F (X,T) : ℂ) * labCorrelation ν X T
  let g := fun (X : ℝ) => ∫ T, f X T
  have hi (X : ℝ) : Integrable (f X) volume := by
    have h : Continuous (fun T => labCorrelation ν X T) :=
      labCorrelation_continuous.comp (continuous_const.prodMk continuous_id)
    exact ((continuous_ofReal.comp (hc.comp (continuous_const.prodMk continuous_id))).mul
      h).integrable_of_hasCompactSupport
        ((time_support hk X).comp_left (g := Complex.ofReal) ofReal_zero).mul_right
  have he (X : ℝ) : (∫ T, (F (X,T) : ℂ) * labResponse ν X T) = I * (g X - conj (g X)) := by
    have hj : Integrable (fun T => conj (f X T)) volume := by
      have h : Continuous (fun T => labCorrelation ν X T) :=
        labCorrelation_continuous.comp (continuous_const.prodMk continuous_id)
      have h' : Continuous (fun T => conj (f X T)) := by unfold f; fun_prop
      exact (hi X).norm.mono' h'.aestronglyMeasurable (ae_of_all _ fun _ => by simp)
    rw [show g X = ∫ T, f X T from rfl, ← integral_conj, ← integral_sub (hi X) hj,
      ← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun T => ?_
    simp only [f,labResponse_eq,map_mul,conj_ofReal]
    ring
  have h0 (X : ℝ) (hX : X ∉ Prod.fst '' tsupport F) : g X = 0 := by
    have hz (T : ℝ) : F (X,T) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hX ⟨(X,T),h,rfl⟩)
    simp [g,f,hz]
  obtain ⟨S,hS⟩ := latticeSum_finite hn (hk.isCompact.image continuous_fst)
  simp only [sampledResponse, he]
  change latticeSum n (fun X => I * (g X - conj (g X))) = I * (latticeSum n g - conj (latticeSum n g))
  rw [hS _ (fun X hX => by simp [h0 X hX]), hS _ h0]
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, map_sum, map_mul, map_inv₀, conj_ofReal]
  ring

theorem sampledCorrelation_bound [IsFiniteMeasure ν] (hn : 0 < n)
    (hz : ∀ᵐ q ∂ν, |q.1| ≤ Real.pi*n) (hc : Continuous F) (hk : HasCompactSupport F)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ q : Lab, ‖spacetimePacket F q‖ ≤ C * spaceWeight q)
    (hi : Integrable (spacetimePacket F) ν) :
    ‖sampledCorrelation ν n F - ∫ q, spacetimePacket F q ∂ν‖ ≤
      C * aliasMass * ((n^2)⁻¹ * ν.real univ) := by
  have h := lattice_probe (f := fun q => timeSlice F q.2) hn hz
    (fun _ => timeSlice_continuous hc hk _) (hk.isCompact.image continuous_fst)
    (fun _ _ hX => timeSlice_zero hX _) hC (fun q u => hb (u,q.2))
    (fun X => (timeSlice_fubini hc hk X).1) hi
  simpa only [(timeSlice_fubini (ν := ν) hc hk _).2, sampledCorrelation, spacetimePacket] using h

end Quench
end
