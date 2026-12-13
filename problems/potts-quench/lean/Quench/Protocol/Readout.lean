module

public import Quench.Protocol.Observation

/-!
# Varying the detector

Linearity in the measured observable upgrades the fixed-detector
convergence to local uniformity jointly in all detector
coefficients and the preparation and pulse settings.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open scoped InnerProductSpace Classical

variable {ι κ Y : Type*} [Fintype κ] {l : Filter ι}

theorem local_linear_combination [TopologicalSpace Y]
    {F : κ → ι → Y → ℂ} {f : κ → Y → ℂ}
    (h : ∀ j, TendstoLocallyUniformly (F j) (f j) l) :
    TendstoLocallyUniformly
      (fun i (y : Y × (κ → ℝ)) => ∑ j, (y.2 j:ℂ) * F j i y.1)
      (fun y => ∑ j, (y.2 j:ℂ) * f j y.1) l := by
  apply tendstoLocallyUniformly_iff_forall_tendsto.mpr
  intro y
  rw [uniformity_eq_comap_nhds_zero,tendsto_comap_iff]
  simp only [Function.comp_def,← Finset.sum_sub_distrib,← mul_sub]
  have he (j : κ) : Tendsto
      (fun p : ι × Y × (κ → ℝ) => (p.2.2 j:ℂ) * (F j p.1 p.2.1 - f j p.2.1))
      (l ×ˢ 𝓝 y) (𝓝 0) := by
    have hs := tendstoLocallyUniformly_iff_forall_tendsto.mp
      ((h j).comp (Prod.fst : Y × (κ → ℝ) → Y) continuous_fst) y
    rw [uniformity_eq_comap_nhds_zero,tendsto_comap_iff] at hs
    have ht : Tendsto (fun p : ι × Y × (κ → ℝ) => (p.2.2 j:ℂ)) (l ×ˢ 𝓝 y) (𝓝 (y.2 j:ℂ)) :=
      ((Complex.continuous_ofReal.comp ((continuous_apply j).comp continuous_snd)).tendsto
        y).comp tendsto_snd
    simpa only [mul_zero,Function.comp_def] using ht.mul hs
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun j _ => he j)

theorem detector_field_sum {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype J]
    (X : κ → H →ₗ[ℂ] H) (a : κ → ℝ) (v : Columns J H) :
    detector (field X a) v = ∑ j, (a j:ℂ) * detector (X j) v := by
  simp only [detector,PiLp.inner_apply,leftAction_apply,field,LinearMap.sum_apply,
    LinearMap.smul_apply,inner_sum,inner_smul_right,Finset.mul_sum]
  rw [Finset.sum_comm]

namespace Family

variable (A B : Family ι κ)

def readout (n : ℕ) (i : ι) (y : Settings κ n × (κ → ℝ)) :=
  A.observation n y.2 i y.1

theorem readout_basis (n : ℕ) (i : ι) (y : Settings κ n × (κ → ℝ)) :
    A.readout n i y =
      ∑ j, (y.2 j:ℂ) * A.observation n (Pi.single j (1:ℝ)) i y.1 := by
  have he (j : κ) : field (A.marks i) (Pi.single j (1:ℝ)) = A.marks i j := by
    simp [field,Pi.single_apply,ite_smul]
  simp only [readout,observation,he]
  exact detector_field_sum _ _ _

variable [l.NeBot] [l.IsCountablyGenerated]

theorem readout_compare (hd : Words l (fun i => A.data i - B.data i)) (n : ℕ) :
    TendstoLocallyUniformly (fun i y => A.readout n i y - B.readout n i y) (fun _ => 0) l := by
  have ht := local_linear_combination
    (fun j => A.observations_compare B hd n (Pi.single j (1:ℝ)))
  simpa only [readout_basis,mul_zero,Finset.sum_const_zero,mul_sub,Finset.sum_sub_distrib] using ht

theorem readout_limits (h : WordLimits l A.data) (n : ℕ) :
    ∃ f, Continuous f ∧ TendstoLocallyUniformly (A.readout n) f l := by
  choose f hf ht using fun j => A.observation_limits h n (Pi.single j (1:ℝ))
  refine ⟨fun y => ∑ j, (y.2 j:ℂ) * f j y.1,continuous_finsetSum Finset.univ (fun j _ =>
    (Complex.continuous_ofReal.comp ((continuous_apply j).comp continuous_snd)).mul
      ((hf j).comp continuous_fst)),?_⟩
  have he : A.readout n = (fun i y =>
      ∑ j, (y.2 j:ℂ) * A.observation n (Pi.single j (1:ℝ)) i y.1) :=
    funext fun i => funext (A.readout_basis n i)
  rw [he]
  exact local_linear_combination ht

end Family

end Quench.Protocol
end
