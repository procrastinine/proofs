module

public import Kpz.Profile.WaveSquareArcs
public import Kpz.Profile.WaveSquareDivided
public import Kpz.Profile.WaveSquareBounded

/-!
# Recovering the analytic limit from the finite-colour estimates

The flag bounds make the angular kernels eventually bounded on each
compact square. The operator estimate fixes their limit on real arcs.
Continuing separately in the two angles determines the limit on every
pair of nonzero spectral points.
-/

@[expose] public section

noncomputable section

open Set Filter Metric
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate.Square

def CompactBound (F : ℕ → ℂ × ℂ → ℂ) :=
  ∀ R : ℝ, ∃ M, 0 ≤ M ∧ ∀ᶠ n in atTop, ∀ z v : ℂ, ‖z‖ ≤ R → ‖v‖ ≤ R →
    ‖coordinates 1 (F n) (z,v)‖ ≤ M

variable {F g : ℕ → ℂ × ℂ → ℂ} {f : ℂ × ℂ → ℂ} {L T : ℝ}

lemma Realized.difference_bound (ht : 0 ≤ T)
    (hg : ∀ᶠ n in atTop, Realized n T (g n))
    (hf : DifferentiableOn ℂ f nonzero) :
    CompactBound (fun n => g n - f) := by
  intro R
  obtain ⟨M,hM,hg'⟩ := angular_bound ht hg R
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:ℂ × ℂ) R).exists_bound_of_continuousOn
    (entire_angles hf).continuous.continuousOn
  refine ⟨M + |B|,by positivity,?_⟩
  filter_upwards [hg'] with n hn
  intro z v hz hv
  have hp : (z,v) ∈ closedBall (0:ℂ × ℂ) R := by
    simpa only [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff] using And.intro hz hv
  exact (norm_sub_le _ _).trans (add_le_add (hn z v hz hv) ((hB _ hp).trans (le_abs_self _)))

theorem CompactBound.converges (hb : CompactBound F)
    (hL : 10^27 ≤ L) (ht : 0 ≤ T) (hT : T ≤ L)
    (hf : ∀ᶠ n in atTop, Dynamics (F n) L n T)
    (hd : ∀ᶠ n in atTop, DifferentiableOn ℂ (F n) nonzero)
    (a b : ℂ) (ha : a ≠ 0) (hc : b ≠ 0) :
    Tendsto (fun n => F n (a,b)) atTop (𝓝 0) := by
  obtain ⟨z,rfl⟩ := onto_angles a ha
  obtain ⟨v,rfl⟩ := onto_angles b hc
  let Y := fun n => coordinates 1 (F n)
  have he : ∀ᶠ n in atTop, Differentiable ℂ (Y n) := hd.mono fun n hn => entire_angles hn
  obtain ⟨M,hM,hb'⟩ := hb 2
  have h₀ : ∀ᶠ n in atTop, DoubleDisk (coordinates 1 (F n)) M := by
    filter_upwards [he,hb'] with n hn hn'
    exact ⟨hn.differentiableOn,hn'⟩
  have h₁ (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 0.5) : |x| ≤ 0.995 := by
    rw [abs_of_pos hx.1]
    linarith only [hx.2]
  change Tendsto (fun n => Y n (z,v)) _ _
  apply Divided.point z (F:=fun n w => Y n (w,v))
  · filter_upwards [he] with n hn
    exact hn.comp (show Differentiable ℂ (fun w : ℂ => (w,v)) by fun_prop)
  · obtain ⟨C,hC,hu⟩ := hb (max (Divided.radius z) ‖v‖)
    exact ⟨C,hC,hu.mono fun n hn w hw =>
      hn w v (hw.trans (le_max_left _ _)) (le_max_right _ _)⟩
  intro x hx
  apply Divided.point v (F:=fun n w => Y n ((x:ℂ),w))
  · filter_upwards [he] with n hn
    exact hn.comp (show Differentiable ℂ (fun w : ℂ => ((x:ℂ),w)) by fun_prop)
  · obtain ⟨C,hC,hu⟩ := hb (max ‖(x:ℂ)‖ (Divided.radius v))
    exact ⟨C,hC,hu.mono fun n hn w hw =>
      hn x w (le_max_left _ _) (hw.trans (le_max_right _ _))⟩
  exact fun y hy => Dynamics.real_limit hL ht hT hf hM h₀ (h₁ x hx) (h₁ y hy)

theorem Difference.of_dynamics {n : ℕ} (hL : 10^27 ≤ L) (ht : 0 ≤ T) (hT : T ≤ L)
    (hf : DifferentiableOn ℂ f nonzero)
    (hg : ∀ k, n ≤ k → Realized k T (g k))
    (hd : ∀ᶠ k in atTop, DifferentiableOn ℂ (g k) nonzero)
    (hy : ∀ᶠ k in atTop, Dynamics (g k - f) L k T) :
    Difference (g n - f) n T := by
  have hb := Realized.difference_bound ht ((eventually_ge_atTop n).mono hg) hf
  have h := hb.converges hL ht hT hy (hd.mono fun k hk => hk.sub hf)
  refine ⟨g,hg,?_⟩
  intro a b ha hc
  have hl := (h a b ha hc).const_sub ((g n - f) (a,b))
  rw [sub_zero] at hl
  apply hl.congr'
  filter_upwards with k
  simp

end Kpz.Profile.UniformColour.Certificate.Square
