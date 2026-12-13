module

public import Quench.Rapidities.Jacobian
public import Quench.Rapidities.Persistence

/-!
# Analytic local continuation and compact limits of the full root system
-/

@[expose] public section
noncomputable section

open Finset Filter Set Topology Real MeasureTheory
namespace Quench.Bethe

variable {n : ℕ} {c x y a b m : ℝ} {u : Fin n → ℝ} {z ξ K R : ℝ → ℝ}

variable {ι : Type*} {l : Filter ι} {γ : ℝ} {p : ℝ × ℝ}
  {G X : ι → ℝ} {P : ι → ℝ × ℝ} {U : ι → Fin n → ℝ}

/-- The continuation is analytic in the angle and twist jointly, including
a local analytic extension across either endpoint of the angle interval. -/
theorem Good.implicit (h : Good p u) (hp : p ∈ region) (d : DressAt p.1) :
    ∃ V : ℝ × ℝ → Fin n → ℝ, AnalyticAt ℝ V p ∧ V p = u ∧
      (∀ᶠ q in 𝓝[region] p, Good q (V q)) ∧
      (∀ᶠ w in 𝓝 (p,u), Good w.1 w.2 → V w.1 = w.2) := by
  have hs : ContDiffAt ℝ ⊤ (equations n) (p,u) := (equations_analytic hp.1 u).contDiffAt
  have hn : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  have ht := h.invertible hp d
  unfold jacobian at ht
  let V := hs.implicitFunction hn ht
  have he : V p = u := hs.implicitFunction_apply_self hn ht
  have hv : AnalyticAt ℝ V p := (hs.contDiffAt_implicitFunction hn ht).analyticAt
  refine ⟨V,hv,he,?_,?_⟩
  · have h₀ : Tendsto V (𝓝[region] p) (𝓝 u) := by
      rw [← he]
      exact hv.continuousAt.continuousWithinAt
    refine h.persistent hp d nhdsWithin_le_nhds h₀ self_mem_nhdsWithin ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (hs.eventually_apply_implicitFunction hn ht)] with q hq
    exact hq.trans h.zero
  filter_upwards [hs.eventually_apply_eq_iff_implicitFunction hn ht] with w hw
  intro hg
  exact hw.mp (hg.zero.trans h.zero.symm)

theorem Good.compact (d : DressingFamily) {v : Ultrafilter ι}
    (hp : p ∈ region) (ht : Tendsto P v (𝓝 p))
    (hr : ∀ᶠ i in v, P i ∈ region) (he : ∀ᶠ i in v, Good (P i) (U i)) :
    ∃ u, Good p u ∧ Tendsto U v (𝓝 u) := by
  obtain ⟨b,h₁,h₂⟩ := exists_between (region_twist hp)
  obtain ⟨A,_,hA⟩ := bounded_solutions d n h₂
  have hB : ∀ᶠ i in v, U i ∈ Set.Icc (fun _ => -A) (fun _ => A) := by
    filter_upwards [ht.snd_nhds.abs.eventually_lt_const h₁,hr,he] with i hi hr' he'
    have hu := hA _ hr' hi.le _ he'
    exact ⟨fun j => (abs_le.mp (hu j).le).1,fun j => (abs_le.mp (hu j).le).2⟩
  obtain ⟨u,_,hu⟩ := compact_ultra isCompact_Icc hB
  exact ⟨u,Good.closed hp ht hu he,hu⟩

theorem roots_eq {n : ℕ} {p : ℝ × ℝ} (h : ∃! u : Fin n → ℝ, Good p u) :
    Good p (roots n p) := by
  rw [roots,dite_eq_left h.exists]
  exact h.exists.choose_spec

end Quench.Bethe
end
