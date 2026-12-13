module

public import Quench.Potts.Pressure.PressureDisc

/-!
# Exclusion of a small minimum on a truncated half-strip
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Pressure

open Real Matrix Inversion

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {n : ℕ} {l ε : ℝ}
  {P : Bulk l} (Ω : Vacuum (finRotate n) C) {z w : ℂ}

variable {δ T : ℝ}

theorem minimum (P : Bulk l) (ε : ℝ) (hn : 0 < n) (hq : q C = (2*cos l)^2)
    (hl : 0 ≤ l) (hl' : l < π/2) (hd : 0 < δ) (hg : good C n δ T)
    (he : (core δ T).Nonempty) :
    ∃ z ∈ frontier (core δ T), ∀ u ∈ core δ T, ‖profile Ω P ε z‖ ≤ ‖profile Ω P ε u‖ := by
  have hz (z : ℂ) (h : z ∈ core δ T) :=
    profile_ne Ω P ε hn hq hl hl' hd hg (in_region hd h)
  have hf : DifferentiableOn ℂ (fun z => (profile Ω P ε z)⁻¹) (closure (core δ T)) := by
    rw [show closure (core δ T) = core δ T from HarmonicBox.closed.closure_eq]
    intro z h
    exact ((profile_analytic Ω P ε (region_band hd (in_region hd h))).differentiableAt.inv
      (hz _ h)).differentiableWithinAt
  obtain ⟨z,hz₁,hz₂⟩ := Complex.exists_mem_frontier_isMaxOn_norm
    HarmonicBox.bounded he hf.diffContOnCl
  refine ⟨z,hz₁,?_⟩
  intro u hu
  have hh : ‖(profile Ω P ε u)⁻¹‖ ≤ ‖(profile Ω P ε z)⁻¹‖ := hz₂ (subset_closure hu)
  rwa [norm_inv,norm_inv,inv_le_inv₀ (norm_pos_iff.mpr (hz _ hu))
    (norm_pos_iff.mpr (hz _ (HarmonicBox.sides hz₁).1))] at hh

theorem right {K : ℝ} (hk : 0 < K) (hr : recovers K)
    (hn : 0 < n) (hq : q C = (2*cos l)^2) (hl : 0 ≤ l) (hl' : l < π/2)
    (hd : 0 < δ) (hd' : δ < 1/4) (hg : good C n δ T)
    (hs : ∀ w ∈ segment T, drop P ε K δ w)
    (hz : z ∈ core δ T) (he : z.re = 1/2-δ) :
    ∃ u ∈ core δ T, ‖profile Ω P ε u‖ < ‖profile Ω P ε z‖ := by
  have hw : z+δ ∈ segment T := by
    simp only [segment,HarmonicBox.box,Set.mem_ofPred_eq,Complex.add_re,Complex.ofReal_re,
      Complex.add_im,Complex.ofReal_im,add_zero]
    exact ⟨by linarith,by linarith,hz.2.2⟩
  obtain ⟨u,hu,_,he'⟩ := descent Ω hk hr hn hq hl hl' hd hd' hg hw (hs _ hw)
  exact ⟨u,hu,by simpa using he'⟩

theorem middle {K : ℝ} (hk : 0 < K) (hr : recovers K)
    (hn : 0 < n) (hq : q C = (2*cos l)^2) (hl : 0 ≤ l) (hl' : l < π/2)
    (hne : 1 ≤ (n:ℝ)*ε) (ht : 0 < T) (hm : ∀ z ∈ band, |z.im| = T → 320 ≤ multiplier P ε z)
    (hd : 0 < δ) (hd' : δ < 1/4) (hg : good C n δ T)
    (hs : ∀ w ∈ segment T, drop P ε K δ w) (hw : w ∈ segment T) :
    1 ≤ ‖profile Ω P ε w‖ := by
  obtain ⟨u,hu,he,_⟩ := descent Ω hk hr hn hq hl hl' hd hd' hg hw (hs _ hw)
  obtain ⟨z,hz,hmn⟩ := minimum Ω P ε hn hq hl hl' hd hg ⟨u,hu⟩
  refine le_trans ?_ ((hmn u hu).trans he.le)
  obtain ⟨hz',hside⟩ := HarmonicBox.sides hz
  have hi := in_region hd hz'
  rcases hside with hx|hx|hy
  · exact profile_left Ω P hn hq hl hl' hne hg hi hx
  · obtain ⟨v,hv,hlt⟩ := right Ω hk hr hn hq hl hl' hd hd' hg hs hz' hx
    exact ((hmn v hv).not_gt hlt).elim
  · refine profile_horizontal Ω hn hq hl hl' hd hg hi (hm _ (region_band hd hi) ?_)
    rcases hy with h|h <;> simp [h,ht.le]

theorem eventually_middle (P : Bulk l) (hq : q C = (2*cos l)^2) (hl : 0 ≤ l) (hl' : l < π/2)
    (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, 1 ≤ ‖profile (ringVacuum C n) P ε (1/2)‖ := by
  obtain ⟨K,hk,hr⟩ := disc_recovery
  obtain ⟨T,ht,hm⟩ := height P hε
  obtain ⟨δ,hd,hd',hs⟩ := drops P K T hl hl' hε
  have hn : ∀ᶠ n : ℕ in atTop, 1/ε ≤ (n:ℝ) := tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop _)
  filter_upwards [eventually_good C hd hd' ht,hn,eventually_gt_atTop 0] with n hg he hp
  refine middle (ringVacuum C n) hk hr hp hq hl hl' ((div_le_iff₀ hε).mp he) ht hm hd hd' hg hs ?_
  norm_num [segment,HarmonicBox.box,ht.le]

end Quench.Potts.Pressure
end
