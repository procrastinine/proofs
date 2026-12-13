module

public import Quench.Thermal.LatticeCriterion

/-!
# A single scalar phase measurement

Damping by the spatial rate and the absolute angular frequency removes
both tails. The measured nonnegative integral converges to zero exactly
when the phase congruence holds on every compact spectral limit.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped Real

namespace Quench.Thermal

variable {ν : ℕ → Measure Lab} {σ : ℕ → ℝ → FiniteMeasure ℝ}
    {N : ℕ → ℝ} {A c b x : ℝ} {ρ : ℕ → Measure Transfer}
    {τ : Measure Transfer}

def dampedScore (S : Transfer → ℝ) (p : Transfer) :=
  decay 1 ((p.1:ℝ)+|(p.2:ℝ)|) * S p

theorem dampedScore_controlled {S : Transfer → ℝ} {K : ℝ}
    (hc : Continuous S) (hK : 0 ≤ K) (hb : ∀ p, S p ∈ Icc 0 K) :
    Controlled (attenuate 0 (transferHeat (1/2))) (dampedScore S) := by
  have ht : Continuous (fun p : Transfer => (p.2:ℝ)) :=
    (show Continuous (fun l : ℤ => (l:ℝ)) from continuous_of_discreteTopology).comp continuous_snd
  refine ⟨by unfold dampedScore decay;fun_prop,K*(1+(-(1/2)- -1)⁻¹),fun p => ?_⟩
  have hh : dampedScore S p ≤ (K*Real.exp (-|(p.2:ℝ)|)) * Real.exp (-1*(p.1:ℝ)) := by
    have hu : decay 1 ((p.1:ℝ) + |(p.2:ℝ)|) =
        Real.exp (-|(p.2:ℝ)|) * Real.exp (-1*(p.1:ℝ)) := by
      rw [decay,← Real.exp_add]
      ring_nf
    rw [dampedScore,hu]
    refine (mul_le_mul_of_nonneg_left (hb p).2 (by positivity)).trans_eq ?_
    ring
  have hk : K*Real.exp (-|(p.2:ℝ)|) * (1+|(p.2:ℝ)|) ≤ K := by
    rw [mul_assoc,Real.exp_neg]
    refine mul_le_of_le_one_right hK ?_
    rw [inv_mul_le_iff₀ (Real.exp_pos _),mul_one,add_comm]
    exact Real.add_one_le_exp _
  have hp : 0 ≤ dampedScore S p := mul_nonneg (decay_pos _ _).le (hb p).1
  rw [Real.norm_of_nonneg hp,attenuate,Prod.dist_eq,
    NNReal.dist_eq,Int.dist_eq,Prod.fst_zero,Prod.snd_zero]
  simp only [NNReal.coe_zero,Int.cast_zero,sub_zero,abs_of_nonneg p.1.coe_nonneg]
  rw [max_comm]
  exact hh.trans (two_axis_bound (abs_nonneg _) p.1.coe_nonneg (by positivity)
    (Real.exp_pos _).le hk le_rfl (show (-1:ℝ) < -(1/2) by norm_num))

theorem phaseScore_bound (x : ℝ) (p : Transfer) : ‖phaseFactor x p - 1‖ ^ 2 ∈ Icc (0:ℝ) 4 := by
  have hh : ‖phaseFactor x p - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [phaseFactor,Complex.norm_exp_ofReal_mul_I,norm_one]
    norm_num
  exact ⟨sq_nonneg _,by nlinarith [norm_nonneg (phaseFactor x p - 1)]⟩

theorem phaseError_controlled (x : ℝ) :
    Controlled (attenuate 0 (transferHeat (1/2))) (phaseError x) :=
  dampedScore_controlled (S := fun p => ‖phaseFactor x p - 1‖^2)
    (by unfold phaseFactor;fun_prop) (by norm_num : (0:ℝ) ≤ 4) (phaseScore_bound x)

theorem Expansion.phase_limit (e : Expansion ν ρ N) (h : Chain ν σ N A c b)
    [IsFiniteMeasureOnCompacts τ] (hl : CompactLimit ρ atTop τ) (x : ℝ) :
    Tendsto (fun i => ∫ p, phaseError x p ∂ρ i) atTop (𝓝 (∫ p, phaseError x p ∂τ)) :=
  hl.attenuated 0 (transferHeat_positive _) (e.eventually_heat h (by norm_num))
    (phaseError_controlled x)

theorem Expansion.test_criterion (e : Expansion ν ρ N) (h : Chain ν σ N A c b)
    {F : Transfer → ℝ} (hf : Controlled (attenuate 0 (transferHeat (1/2))) F)
    {P : Measure Transfer → Prop}
    (heq : ∀ τ, TransferGrowth τ b → (P τ ↔ (∫ p, F p ∂τ) = 0)) :
    (∀ τ, TransferCluster ρ τ → P τ) ↔
      Tendsto (fun i => ∫ p, F p ∂ρ i) atTop (𝓝 0) := by
  have limit {τ : Measure Transfer} [IsFiniteMeasureOnCompacts τ] {φ : ℕ → ℕ}
      (hp : Tendsto φ atTop atTop) (hl : CompactLimit (ρ ∘ φ) atTop τ) :
      Tendsto (fun i => ∫ p, F p ∂ρ (φ i)) atTop (𝓝 (∫ p, F p ∂τ)) :=
    hl.attenuated 0 (transferHeat_positive _)
      ((e.subsequence φ).eventually_heat (h.subsequence hp) (by norm_num)) hf
  refine ⟨fun ht => ?_,fun he τ ⟨_,φ,hφ,hl⟩ => ?_⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    by_contra hn
    obtain ⟨φ,hφ,hf⟩ := exists_seq_forall_of_frequently (not_eventually.mp hn)
    obtain ⟨η,hi,ψ,hψ,hl⟩ := (e.subsequence φ).extract (h.subsequence hφ)
    have hv := hφ.comp hψ.tendsto_atTop
    have hg := (e.subsequence (φ ∘ ψ)).limit_growth (h.subsequence hv) hl
    have hm := limit hv hl
    rw [(heq _ hg).mp (ht η ⟨hi,_,hv,hl⟩)] at hm
    obtain ⟨i,hh⟩ := (Metric.tendsto_nhds.mp hm ε hε).exists
    exact hf (ψ i) hh
  · rw [heq _ ((e.subsequence φ).limit_growth (h.subsequence hφ) hl)]
    exact tendsto_nhds_unique (limit hφ hl)
      (he.comp hφ)

theorem Expansion.scalar (e : Expansion ν ρ N) (h : Chain ν σ N A c b) (x : ℝ) :
    (∀ τ, TransferCluster ρ τ → Phase τ x) ↔
      Tendsto (fun i => ∫ p, phaseError x p ∂ρ i) atTop (𝓝 0) :=
  e.test_criterion h (phaseError_controlled x) (P := fun τ => Phase τ x)
    (fun _ hg => phase_iff hg x)

end Quench.Thermal
end
