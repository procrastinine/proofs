module

public import Quench.Rapidities.Closed

/-!
# Persistence of the staircase bound under continuation
-/

@[expose] public section
noncomputable section

open Finset Filter Set Topology Real MeasureTheory
namespace Quench.Bethe

variable {n : ℕ} {c x y a b m : ℝ} {u : Fin n → ℝ} {z ξ K R : ℝ → ℝ}

variable {ι : Type*} {l : Filter ι} {γ : ℝ} {p : ℝ × ℝ}
  {G X : ι → ℝ} {P : ι → ℝ × ℝ} {U : ι → Fin n → ℝ}

/-- Test a local assertion on every ultrafilter approaching a parameter. -/
theorem eventually_of_ultra {B : ι → Prop}
    (h : ∀ v : Ultrafilter ι, (v : Filter ι) ≤ l → ∀ᶠ i in v, B i) :
    ∀ᶠ i in l, B i := by
  by_contra he
  rw [not_eventually,frequently_iff_neBot] at he
  obtain ⟨v,hv⟩ := exists_ultrafilter_iff.mpr he
  have h₀ := le_inf_iff.mp hv
  have h₁ : ∀ᶠ i in v, ¬ B i := le_principal_iff.mp h₀.2
  obtain ⟨i,hi,hi'⟩ := (h₁.and (h v h₀.1)).exists
  exact hi hi'

theorem compact_ultra {E : Type*} [TopologicalSpace E] {S : Set E} (hs : IsCompact S)
    {v : Ultrafilter ι} {f : ι → E} (h : ∀ᶠ i in v, f i ∈ S) :
    ∃ x ∈ S, Tendsto f v (𝓝 x) := by
  obtain ⟨x,hx,ht⟩ := hs.ultrafilter_le_nhds (v.map f) (by
    rw [Ultrafilter.coe_map,le_principal_iff,Filter.mem_map]
    exact h)
  rw [Ultrafilter.coe_map] at ht
  exact ⟨x,hx,ht⟩

theorem extended_limit (v : Ultrafilter ι) (X : ι → ℝ) :
    Tendsto X v atTop ∨ Tendsto X v atBot ∨ ∃ x, Tendsto X v (𝓝 x) := by
  by_cases ht : Tendsto X v atTop
  · exact .inl ht
  by_cases hb : Tendsto X v atBot
  · exact .inr (.inl hb)
  rw [tendsto_atTop] at ht
  rw [tendsto_atBot] at hb
  obtain ⟨b,hb'⟩ := not_forall.mp ht
  obtain ⟨a,ha'⟩ := not_forall.mp hb
  have hl := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp ha')
  have hr := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hb')
  have h : ∀ᶠ i in v, X i ∈ Set.Icc a b := (hl.and hr).mono
    (fun _ hi => ⟨le_of_not_ge hi.1,le_of_not_ge hi.2⟩)
  obtain ⟨x,_,hx⟩ := compact_ultra isCompact_Icc h
  exact .inr (.inr ⟨x,hx⟩)

namespace Good

variable (h : Good p u) (hp : p ∈ region) (d : DressAt p.1)

include h hp d

theorem persistent_point {v : Ultrafilter ι}
    (ht : Tendsto P v (𝓝 p)) (hu : Tendsto U v (𝓝 u))
    (hr : ∀ᶠ i in v, P i ∈ region) (he : ∀ᶠ i in v, equations n (P i,U i) = 0) (X : ι → ℝ) :
    ∀ᶠ i in v, |deviation (U i) (ray (P i).1 (U i)) (P i).2 (X i)| ≤ 1/2 := by
  have hg := hr.mono fun _ hi => region_gamma hi
  rcases extended_limit v X with hx|hx|⟨x,hx⟩
  · exact extreme_bound ht hp (ray_top_joint ht.fst_nhds hu hx hp.1 hg) (moving_top hu hx)
  · exact extreme_bound ht hp (ray_bot_joint ht.fst_nhds hu hx hp.1 hg) (moving_bot hu hx)
  by_cases he' : x ∈ Set.range u
  · obtain ⟨j,rfl⟩ := he'
    exact h.bound_near_jump hp d ht hu hx hr he
  exact ((deviation_limit hp ht hu hx he').abs.eventually_lt_const
    (h.strict hp d he')).mono fun _ hi => hi.le

/-- For nearby solutions of the equations, all the inequalities hold at
once. A violating point can approach a jump, a regular point or either end.
The first case uses positive derivative and the last uses the strict twist
window. -/
theorem persistent (ht : Tendsto P l (𝓝 p)) (hu : Tendsto U l (𝓝 u))
    (hr : ∀ᶠ i in l, P i ∈ region) (he : ∀ᶠ i in l, equations n (P i,U i) = 0) :
    ∀ᶠ i in l, Good (P i) (U i) := by
  refine eventually_of_ultra fun v hv => ?_
  let B (i : ι) (x : ℝ) := |deviation (U i) (ray (P i).1 (U i)) (P i).2 x| ≤ 1/2
  let X i := Classical.epsilon (fun x => ¬ B i x)
  have hb := h.persistent_point hp d (ht.mono_left hv) (hu.mono_left hv)
    (hr.filter_mono hv) (he.filter_mono hv) X
  filter_upwards [hb,he.filter_mono hv,(ordered_eventually hu h.ordered).filter_mono hv]
    with i hi hi' hu'
  refine ⟨hu',equations_zero.mp hi',fun x => ?_⟩
  by_contra hn
  exact (Classical.epsilon_spec (p := fun y => ¬ B i y) ⟨x,hn⟩) hi

end Good

end Quench.Bethe
end
