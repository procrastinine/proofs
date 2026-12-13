module

public import Quench.Waves.Free

/-!
# Continuation from an open piece of the physical parameter region
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology Real
namespace Quench.Bethe

open Four
open scoped Classical

variable {n : ℕ}
variable {γ c x y : ℝ} {u : Fin n → ℝ}

variable {p : ℝ × ℝ}

/-- The relative analytic germ suffices even at an endpoint of the angle interval. -/
theorem region_zero {F : ℝ × ℝ → ℂ}
    (ha : ∀ p ∈ region, ∃ G, AnalyticAt ℝ G p ∧ F =ᶠ[𝓝[region] p] G)
    (hne : ∀ᶠ q in 𝓝[region] (π/2,(0:ℝ)), F q = 0)
    (hp : p ∈ region) : F p = 0 := by
  let U := Set.Ioo (0:ℝ) (π/2) ×ˢ Set.Ioo (-(1/2:ℝ)) (1/2)
  have hu : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hsub : U ⊆ region :=
    fun _ h => ⟨⟨h.1.1.le,h.1.2.le⟩,h.2⟩
  have hall : region ⊆ closure U := by
    unfold U
    rw [closure_prod_eq,closure_Ioo (by linarith [pi_pos] : (0:ℝ) ≠ π/2),
      closure_Ioo (by norm_num : -(1/2:ℝ) ≠ 1/2)]
    exact fun _ h => ⟨h.1,⟨h.2.1.le,h.2.2.le⟩⟩
  have ho : AnalyticOnNhd ℝ F U := by
    intro q hq
    obtain ⟨G,hg,he⟩ := ha q (hsub hq)
    rw [nhdsWithin_eq_nhds.mpr (mem_of_superset (hu.mem_nhds hq) hsub)] at he
    exact hg.congr he.symm
  have hzero : Set.EqOn F (fun _ => (0:ℂ)) U := by
    have hm := mem_closure_iff_nhdsWithin_neBot.mp (hall free_region)
    have ht := (eventually_nhdsWithin_iff.mp hne).eventually_nhds
    obtain ⟨q,hq,hg⟩ := (eventually_mem_nhdsWithin.and (ht.filter_mono
      (nhdsWithin_le_nhds (s := U)))).exists
    refine ho.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const)
      (isPreconnected_Ioo.prod isPreconnected_Ioo) hq ?_
    filter_upwards [hg,hu.mem_nhds hq] with x hx hx'
    exact hx (hsub hx')
  have hm := mem_closure_iff_nhdsWithin_neBot.mp (hall hp)
  obtain ⟨G,hg,he⟩ := ha p hp
  have hc : ContinuousWithinAt F region p := hg.continuousAt.continuousWithinAt.congr_of_eventuallyEq
    he (mem_of_mem_nhdsWithin hp he)
  exact tendsto_nhds_unique_of_eventuallyEq (hc.mono hsub) tendsto_const_nhds
    (eventually_mem_nhdsWithin.mono fun _ hx => hzero hx)

theorem seamPhase_analytic (p : ℝ × ℝ) (b : Bit) :
    AnalyticAt ℝ (fun q : ℝ × ℝ => seamPhase q.2 b) p := by
  have hf : AnalyticAt ℝ (fun q : ℝ × ℝ => (q.2:ℂ)) p :=
    (Complex.ofRealCLM.analyticAt _).comp analyticAt_snd
  have he : AnalyticAt ℝ Complex.exp (2 * (π:ℂ) * p.2 * sign b * Complex.I) :=
    analyticAt_cexp.restrictScalars
  exact he.comp (f := fun q : ℝ × ℝ => 2 * (π:ℂ) * q.2 * sign b * Complex.I)
    (((analyticAt_const.mul hf).mul analyticAt_const).mul analyticAt_const)

theorem B_analytic [NeZero n] (p : ℝ × ℝ) (i j : Half n) :
    AnalyticAt ℝ (fun q : ℝ × ℝ => B n q.1 q.2 i j) p := by
  have hc : AnalyticAt ℝ (fun q : ℝ × ℝ => (cos q.1:ℂ)) p :=
    (Complex.ofRealCLM.analyticAt _).comp (analyticAt_cos.comp analyticAt_fst)
  unfold B arrowMatrix
  apply univ.analyticAt_fun_sum
  intro k _
  have he : AnalyticAt ℝ
      (fun q : ℝ × ℝ => if i=j then (cos q.1:ℂ) else 0) p := by
    by_cases h : i=j <;> simp only [h,ite_true,ite_false]
    · exact hc
    exact analyticAt_const
  apply AnalyticAt.add
  · by_cases h : vertical i.val k = 0 <;> simp only [h,ite_true,ite_false]
    · exact he.add analyticAt_const
    exact analyticAt_const
  by_cases h : horizontal i.val k = 0 <;> simp only [h,ite_true,ite_false]
  · apply he.add
    by_cases hj : even i.val k = j.val <;> simp only [hj,ite_true,ite_false]
    · by_cases hk : k=0 <;> simp only [hk,ite_true,ite_false]
      · exact seamPhase_analytic _ _
      exact analyticAt_const
    exact analyticAt_const
  exact analyticAt_const

def characteristic (n : ℕ) [NeZero n] (e : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :=
  (B n q.1 q.2 - (e q : ℂ) • (1 : Matrix (Half n) (Half n) ℂ)).det

theorem characteristic_analytic (n : ℕ) [NeZero n]
    {e : ℝ × ℝ → ℝ} (he : AnalyticAt ℝ e p) :
    AnalyticAt ℝ (characteristic n e) p := by
  have he' : AnalyticAt ℝ (fun q => (e q:ℂ)) p :=
    (Complex.ofRealCLM.analyticAt _).comp he
  unfold characteristic
  simp only [Matrix.det_apply',Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  refine univ.analyticAt_fun_sum fun σ _ => analyticAt_const.mul ?_
  exact univ.analyticAt_fun_prod fun i _ =>
    (B_analytic p _ _).sub (he'.mul analyticAt_const)

end Quench.Bethe
end
