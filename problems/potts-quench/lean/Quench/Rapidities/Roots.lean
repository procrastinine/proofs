module

public import Quench.Rapidities.Free
public import Quench.Rapidities.Continuation
public import Quench.Bethe.CriticalFamily

/-!
# The unique ordered filled branch at every critical angle
-/

@[expose] public section
noncomputable section

open Finset Filter Set Topology Real MeasureTheory
namespace Quench.Bethe

variable {n : ℕ} {c x y a b m : ℝ} {u : Fin n → ℝ} {z ξ K R : ℝ → ℝ}

variable {p : ℝ × ℝ} {γ : ℝ}

theorem region_mk (hg : 0 ≤ γ) (hg' : γ ≤ π/2) (hc : |c| < 1/2) :
    (γ,c) ∈ region := ⟨⟨hg,hg'⟩,abs_lt.mp hc⟩

/-- In the prescribed staircase window the ordered solution is unique.
The proof continues the property of uniqueness from the free-fermion
point along the whole parameter rectangle. -/
theorem roots_unique (n : ℕ) (hp : p ∈ region) : ∃! u : Fin n → ℝ, Good p u :=
  unique_propagates phaseDressing
    ⟨(π/2,0),region_mk (by positivity) le_rfl (by norm_num),free_good n⟩ p hp

theorem roots_good (n : ℕ) (hp : p ∈ region) : Good p (roots n p) :=
  roots_eq (roots_unique n hp)

theorem roots_filled (n : ℕ) (hp : p ∈ region) :
    Filled (phaseDensity p.1 (1/2)) (phaseDensity p.1 1) (smoothing (phaseP p.1))
      (roots n p) (ray p.1 (roots n p)) p.2 :=
  (roots_good n hp).filled hp (phaseDressing _ hp.1.1 hp.1.2)

theorem roots_ordered (n : ℕ) (hp : p ∈ region) : StrictMono (roots n p) :=
  (roots_good n hp).ordered

theorem roots_phase (n : ℕ) (hp : p ∈ region) (j : Fin n) :
    ray p.1 (roots n p) (roots n p j) = quantum j + p.2 :=
  (roots_good n hp).root j

theorem roots_cross (n : ℕ) (hp : p ∈ region) (j : Fin n) :
    0 < deriv (ray p.1 (roots n p)) (roots n p j) :=
  (roots_good n hp).crossing hp (phaseDressing _ hp.1.1 hp.1.2) (roots_phase n hp j)

theorem roots_local (n : ℕ) (hp : p ∈ region) :
    ∃ V : ℝ × ℝ → Fin n → ℝ, AnalyticAt ℝ V p ∧ roots n =ᶠ[𝓝[region] p] V := by
  obtain ⟨V,hV,_,h,_⟩ := (roots_good n hp).implicit hp (phaseDressing _ hp.1.1 hp.1.2)
  refine ⟨V,hV,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with q hq hq'
  exact (roots_unique n hq').unique (roots_good n hq') hq

theorem roots_continuous (n : ℕ) : ContinuousOn (roots n) region := by
  intro p hp
  obtain ⟨V,hV,he⟩ := roots_local n hp
  exact hV.continuousAt.continuousWithinAt.congr_of_eventuallyEq he
    (mem_of_mem_nhdsWithin hp he)

theorem roots_analytic (n : ℕ) (hg : 0 < γ) (hg' : γ < π/2) (hc : |c| < 1/2) :
    AnalyticAt ℝ (roots n) (γ,c) := by
  have hp := region_mk hg.le hg'.le hc
  obtain ⟨V,hV,he⟩ := roots_local n hp
  have hx : region ∈ 𝓝 (γ,c) := prod_mem_nhds (Icc_mem_nhds hg hg')
    (isOpen_Ioo.mem_nhds (abs_lt.mp hc))
  rw [nhdsWithin_eq_nhds.mpr hx] at he
  exact hV.congr he.symm

theorem roots_twist_analytic (n : ℕ) (hg : 0 ≤ γ) (hg' : γ ≤ π/2) (hc : |c| < 1/2) :
    AnalyticAt ℝ (fun t => roots n (γ,t)) c := by
  have hp := region_mk hg hg' hc
  obtain ⟨V,hV,he⟩ := roots_local n hp
  have ht : Tendsto (fun t => (γ,t)) (𝓝 c) (𝓝[region] (γ,c)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds tendsto_id,
      by
        filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hc)] with t ht
        exact ⟨⟨hg,hg'⟩,ht⟩⟩
  have ha : AnalyticAt ℝ (fun t => (γ,t)) c := analyticAt_const.prod analyticAt_id
  exact (hV.comp ha).congr (ht.eventually he.symm)

end Quench.Bethe
end
