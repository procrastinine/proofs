module

public import Quench.Waves.Analytic

/-!
# The filled energy is an arrow eigenvalue throughout the critical strip
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology Real
namespace Quench.Bethe

open Four
open scoped Classical

variable {n : ℕ}
variable {γ c x y : ℝ} {u : Fin n → ℝ}

theorem circle_continuous : Continuous circle := by unfold circle; fun_prop

theorem coordinate_continuous (n : ℕ) (y : Half n) :
    ContinuousOn (fun p => coordinate n p y) region := by
  have ha (i : Fin n) : ContinuousOn
      (fun q : ℝ × ℝ => (waves q.1 (roots n q)).a i) region := by
    intro p hp
    have h := angle_limit (continuous_fst.continuousWithinAt (x := p) (s := region))
      (tendsto_pi_nhds.mp (roots_continuous n p hp) i) hp.1.1
      (show 0 < (1/2:ℝ) by norm_num) (by linarith [hp.1.2,pi_pos])
    exact circle_continuous.continuousAt.tendsto.comp h
  have hr (i j : Fin n) : ContinuousOn
      (fun q : ℝ × ℝ => (waves q.1 (roots n q)).r i j) region := by
    intro p hp
    have hu := tendsto_pi_nhds.mp (roots_continuous n p hp)
    have h := angle_limit (continuous_fst.continuousWithinAt (x := p) (s := region))
      ((hu j).sub (hu i)) hp.1.1 one_pos (by linarith [hp.1.2])
    exact (circle_continuous.continuousAt.tendsto.comp h).neg
  unfold coordinate Packet.wave Packet.value Packet.point Packet.term Packet.factors
  apply continuousOn_finsetSum
  intro x _
  apply ContinuousOn.mul
  · refine continuousOn_finsetProd _ fun i _ => continuousOn_finsetProd _ fun j _ => ?_
    by_cases h : (x i).val < (x j).val <;> simp only [h,ite_true,ite_false]
    · exact continuousOn_const
    exact hr i j
  exact continuousOn_finsetProd _ fun i _ => (ha i).pow _

theorem characteristic_free (n : ℕ) [NeZero n] :
    ∀ᶠ q in 𝓝[region] (π/2,(0:ℝ)), characteristic n (candidate n) q = 0 := by
  have hc := coordinate_continuous n (Four.start n) _ free_region
  filter_upwards [hc.tendsto.eventually_ne (Fermion.nonzero _ _),
    eventually_mem_nhdsWithin] with q hq hmem
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨coordinate n q,fun he => hq (congrFun he _),?_⟩
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,coordinate_equation n hmem,sub_self]

/-- No global assumption that the coordinate wave is nonzero is required. -/
theorem candidate_det (n : ℕ) [NeZero n] (hg : 0 ≤ γ) (he : γ ≤ π/2) (hc : |c| < 1/2) :
    (B n γ c - (candidate n (γ,c) : ℂ) • (1 : Matrix (Half n) (Half n) ℂ)).det = 0 := by
  change characteristic n (candidate n) (γ,c) = 0
  refine region_zero (p := (γ,c)) (F := characteristic n (candidate n)) ?_
    (characteristic_free n) (region_mk hg he hc)
  intro p hp
  obtain ⟨V,hV,h⟩ := candidate_local n hp
  refine ⟨characteristic n V,characteristic_analytic n hV,?_⟩
  filter_upwards [h] with q hq
  rw [characteristic,characteristic,hq]

end Quench.Bethe
end
