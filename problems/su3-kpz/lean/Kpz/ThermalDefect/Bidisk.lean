import Kpz.ThermalDefect.Quotient
import Kpz.ThermalDefect.Hartogs

/-!
# Joint analyticity of the limiting ratios

The bulk parameter is continued from the real axis. The second argument
need only vary holomorphically in a neighbourhood of a fixed point.
-/

noncomputable section
open Filter Topology Set Metric
open Kpz.Yangian.Thermodynamic

namespace Kpz.ThermalDefect


variable {P : ℕ → ℂ → ℂ} {N : ℕ → ℂ → ℂ → ℂ} {c : ℂ} {s : ℝ}

theorem analytic_limit {a : ℂ} {r : ℝ} {F : ℕ → ℂ × ℂ → ℂ} {f : ℂ × ℂ → ℂ}
    (hr : 0 < r) (hs : 0 < s)
    (he : ∀ᶠ n in atTop, DifferentiableOn ℂ (F n) (ball a r ×ˢ ball c s))
    (hu : TendstoUniformlyOn F f atTop (ball a r ×ˢ ball c s)) :
    AnalyticAt ℂ f (a,c) := by
  have h₁ := closedBall_subset_ball (x:=a) (half_lt_self hr)
  have h₂ := closedBall_subset_ball (x:=c) (half_lt_self hs)
  refine Cauchy.bidisk (half_pos hr) (half_pos hs) f
    ((hu.continuousOn (he.frequently.mono (fun _ h => h.continuousOn))).mono
      (Set.prod_mono h₁ h₂)) ?_ ?_
  · intro v hv
    let g := fun u : ℂ => (u,v)
    have h : MapsTo g (ball a r) (ball a r ×ˢ ball c s) := fun _ h => ⟨h,h₂ hv⟩
    have hg : Differentiable ℂ g := differentiable_id.prodMk (differentiable_const _)
    exact ((((hu.comp g).mono h).tendstoLocallyUniformlyOn).differentiableOn
      (he.mono fun _ hn => hn.comp hg.differentiableOn h) isOpen_ball).mono h₁
  · intro u hu'
    let g := fun v : ℂ => (u,v)
    have h : MapsTo g (ball c s) (ball a r ×ˢ ball c s) := fun _ h => ⟨h₁ hu',h⟩
    have hg : Differentiable ℂ g := (differentiable_const _).prodMk differentiable_id
    exact ((((hu.comp g).mono h).tendstoLocallyUniformlyOn).differentiableOn
      (he.mono fun _ hn => hn.comp hg.differentiableOn h) isOpen_ball).mono h₂

theorem Controlled.analytic (hn : Controlled (ball c s) N) (hp : Normalized P)
    (ht : Regular P) (hs : 0 < s)
    (hd : ∀ n : ℕ, DifferentiableOn ℂ (fun p : ℂ × ℂ => N n p.1 p.2) (univ ×ˢ ball c s))
    {q C : ℝ} (hq : 0 < q) (hq' : q < 1) (hc : 0 ≤ C)
    (hh : ∀ᶠ n in atTop, ∀ x : ℝ, |x| ≤ 1 → ∀ i ∈ ball c s,
      ‖quotients N P (n+1) (x,i) - quotients N P n (x,i)‖ ≤ C*q^n) :
    ∃ g : ℂ × ℂ → ℂ, AnalyticAt ℂ g (0,c) ∧
      ∀ᶠ p in 𝓝 ((0:ℂ),c), Tendsto (fun n => quotients N P n p) atTop (𝓝 (g p)) := by
  obtain ⟨r,hr,h₀,g,hu⟩ := hn.uniform hp ht hq hq' hc hh
  refine ⟨g,analytic_limit hr hs ?_ hu,?_⟩
  · filter_upwards [h₀,hp.entire.holomorphic] with n h₁ h₂
    have hm : DifferentiableOn ℂ (fun p : ℂ × ℂ => N n p.1 p.2)
        (ball (0:ℂ) r ×ˢ ball c s) := (hd n).mono (fun _ h => ⟨trivial,h.2⟩)
    have hg : Differentiable ℂ (fun p : ℂ × ℂ => P n p.1) :=
      h₂.comp (show Differentiable ℂ (fun p : ℂ × ℂ => p.1) from differentiable_fst)
    intro p h
    have hinv : DifferentiableAt ℂ (fun z : ℂ => z⁻¹) (P n p.1) :=
      differentiableAt_inv_iff.mpr (h₁ _ h.1)
    rw [show quotients N P n = (fun p : ℂ × ℂ => N n p.1 p.2) *
      ((fun z : ℂ => z⁻¹) ∘ fun p => P n p.1) by funext q; exact div_eq_mul_inv _ _]
    exact (hm p h).mul (hinv.comp p (hg p)).differentiableWithinAt
  · filter_upwards [prod_mem_nhds (ball_mem_nhds 0 hr) (ball_mem_nhds c hs)] with p hp
    exact hu.tendsto_at hp

end Kpz.ThermalDefect
