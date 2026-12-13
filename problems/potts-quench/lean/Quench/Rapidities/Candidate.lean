module

public import Quench.Rapidities.Roots
public import Quench.Rapidities.Critical

/-!
# The analytic eigenvalue expression on the filled branch
-/

@[expose] public section
noncomputable section

open Finset Filter Set Topology Real MeasureTheory
namespace Quench.Bethe

variable {n : ℕ} {c x y a b m : ℝ} {u : Fin n → ℝ} {z ξ K R : ℝ → ℝ}

variable {p : ℝ × ℝ} {γ : ℝ}

/-- The Bethe sum in the normalization of the dimensionless arrow operator. -/
def candidate (n : ℕ) (p : ℝ × ℝ) :=
  2*π*scaledSin p.1 1 * ∑ j, phaseDensity p.1 (1/2) (roots n p j)

theorem candidate_zero (n : ℕ) (c : ℝ) :
    candidate n (0,c) = 2*π * ∑ j, rational (1/2) (roots n (0,c) j) := by simp [candidate]

theorem candidate_local (n : ℕ) (hp : p ∈ region) :
    ∃ V : ℝ × ℝ → ℝ, AnalyticAt ℝ V p ∧ candidate n =ᶠ[𝓝[region] p] V := by
  obtain ⟨U,hU,h⟩ := roots_local n hp
  let V (q : ℝ × ℝ) := 2*π*scaledSin q.1 1 * ∑ j, phaseDensity q.1 (1/2) (U q j)
  have hj (j : Fin n) : AnalyticAt ℝ (fun q => U q j) p :=
    (analyticAt_pi_iff (f := fun j q => U q j)).mp hU j
  have hd (j : Fin n) : AnalyticAt ℝ (fun q => phaseDensity q.1 (1/2) (U q j)) p :=
    phaseDensity_analytic analyticAt_fst (hj j) hp.1.1 (by norm_num)
      (by linarith [hp.1.2,pi_pos])
  refine ⟨V,(analyticAt_const.mul (scaledSin_analytic analyticAt_fst analyticAt_const)).mul
    (Finset.univ.analyticAt_fun_sum fun j _ => hd j),?_⟩
  filter_upwards [h] with q hq
  simp only [V,candidate,hq]

theorem candidate_continuous (n : ℕ) : ContinuousOn (candidate n) region := by
  intro p hp
  obtain ⟨V,hV,he⟩ := candidate_local n hp
  exact hV.continuousAt.continuousWithinAt.congr_of_eventuallyEq he (mem_of_mem_nhdsWithin hp he)

theorem candidate_analytic (n : ℕ) (hg : 0 < γ) (hg' : γ < π/2) (hc : |c| < 1/2) :
    AnalyticAt ℝ (candidate n) (γ,c) := by
  obtain ⟨V,hV,he⟩ := candidate_local n (region_mk hg.le hg'.le hc)
  have hx : region ∈ 𝓝 (γ,c) := prod_mem_nhds (Icc_mem_nhds hg hg')
    (isOpen_Ioo.mem_nhds (abs_lt.mp hc))
  rw [nhdsWithin_eq_nhds.mpr hx] at he
  exact hV.congr he.symm

theorem candidate_twist_analytic (n : ℕ) (hg : 0 ≤ γ) (hg' : γ ≤ π/2) (hc : |c| < 1/2) :
    AnalyticAt ℝ (fun t => candidate n (γ,t)) c := by
  obtain ⟨V,hV,he⟩ := candidate_local n (region_mk hg hg' hc)
  have ht : Tendsto (fun t => (γ,t)) (𝓝 c) (𝓝[region] (γ,c)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds tendsto_id,
      by
        filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hc)] with t ht
        exact ⟨⟨hg,hg'⟩,ht⟩⟩
  have ha : AnalyticAt ℝ (fun t => (γ,t)) c := analyticAt_const.prod analyticAt_id
  exact (hV.comp ha).congr (ht.eventually he.symm)

theorem candidate_centre (n : ℕ) :
    ContinuousOn (fun γ => candidate n (γ,0)) (Set.Icc 0 (π/2)) ∧
    AnalyticOnNhd ℝ (fun γ => candidate n (γ,0)) (Set.Ioo 0 (π/2)) := by
  have h₀ : |(0:ℝ)| < 1/2 := by norm_num
  refine ⟨(candidate_continuous n).comp (continuous_id.prodMk continuous_const).continuousOn
    (fun _ hg => region_mk hg.1 hg.2 h₀),fun γ hg => ?_⟩
  have ha : AnalyticAt ℝ (fun t => (t,(0:ℝ))) γ := analyticAt_id.prod analyticAt_const
  exact (candidate_analytic n hg.1 hg.2 h₀).comp (f := fun t => (t,(0:ℝ))) ha

/-- The interior estimate does not use spectral identification. -/
theorem candidate_twist (hg : 0 ≤ γ) (hg' : γ ≤ π/2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ c : ℝ, |c| < 1/2 →
      |bareTerm (phaseDensity γ (1/2)) (roots n (γ,c)) -
        twistTerm ((π-2*γ)/(2*(π-γ))) c| ≤ ε := by
  filter_upwards [(critical_kernel hg hg').uniform hε] with n hn
  exact fun c hc => hn c hc.le _ _ (roots_filled n (region_mk hg hg' hc))

theorem branch_of_candidate {α : ℕ → ℝ → ℝ}
    (hg : 0 ≤ γ) (hg' : γ ≤ π/2)
    (hα : ∀ᶠ n in atTop, ContinuousOn (α n) (Set.Icc (-(1/2)) (1/2)) ∧
      ∀ c : ℝ, |c| < 1/2 → α n c = candidate n (γ,c)) :
    Branch (phaseDensity γ (1/2)) (phaseDensity γ 1) (smoothing (phaseP γ))
      (scaledSin γ 1) α := by
  filter_upwards [hα] with n hn
  exact ⟨hn.1,fun c hc => ⟨_,_,roots_filled n (region_mk hg hg' hc),hn.2 _ hc⟩⟩

end Quench.Bethe
end
