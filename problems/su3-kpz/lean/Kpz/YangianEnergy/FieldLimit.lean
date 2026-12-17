import Kpz.YangianEnergy.FieldSlope

/-!
# Thermodynamic limit of the drift and its derivative

The proof requires only commuting extensive fields and zero spin
mean along the one-parameter family of Gibbs states. Blocking can
encode any finite interaction range. The observable is unrestricted.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Yangian Kpz.ThermalState
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.Yangian.Periodic

open Kpz.ThermalHierarchy Filter Topology Set

variable {d m : ℕ} [NeZero d] [NeZero m] {h W Y J : Two d}
    (hh : hᴴ = h) (hw : Wᴴ = W) (hy : Yᴴ = Y) {β : ℝ}
    {g : ℕ → ℝ → ℝ}

include hh hw hy in
theorem field_limit
    (hg : ∀ {n : ℕ} [NeZero n] (hn : 4 ≤ n), g n = fieldDrift m h W Y J β hn)
    (hc : ∀ {n : ℕ} [NeZero n] (hn : 4 ≤ n),
      Commute (hamiltonian hn h) (hamiltonian hn W))
    (hs : ∀ {n : ℕ} [NeZero n] (hn : 4 ≤ n) (s : ℝ),
      Commute (tilt (hamiltonian hn h) β (hamiltonian hn W) s) (hamiltonian hn Y))
    (hz : ∀ {n : ℕ} [NeZero n] (hn : 4 ≤ n) (s : ℝ),
      gibbs (tilt (hamiltonian hn h) β (hamiltonian hn W) s) 1 (hamiltonian hn Y) = 0) :
    Geometric (Ioo (-(1/2)) (1/2)) g ∧
    Geometric (Ioo (-(1/2)) (1/2)) (fun n => deriv (g n)) ∧
    (∀ᶠ n : ℕ in atTop, Differentiable ℝ (g n)) := by
  have h₁ : Geometric {x | |x| ≤ 1} g := by
    refine (fieldMean_geometric hh hw hy J β m).derivative (fun x t => (x,t)) ?_
      (K := 6 * ‖Y‖^2 * ‖J‖) (by positivity) 3 ?_
    · intro x hx t ht
      exact ⟨hx,by rw [abs_of_nonneg ht.1]; linarith [ht.2]⟩
    · filter_upwards [eventually_ge_atTop 4] with n hn
      let _ : NeZero n := ⟨by omega⟩
      intro x _ t ht
      rw [hg hn]
      exact fieldMean_remainder hh hw hy J β hn m x (hs hn x) (hz hn x) ht
  refine ⟨?_, h₁.derivative (fun x t => x+t) ?_
    (K := 6 * ‖W‖^2 * (‖Y‖ * ‖J‖)) (by positivity) 4 ?_, ?_⟩
  · obtain ⟨C,ρ,hC,hp,hr,he⟩ := h₁
    refine ⟨C,ρ,hC,hp,hr,?_⟩
    filter_upwards [he] with n hn x hx
    exact hn x (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  · intro x hx t ht
    change |x+t| ≤ 1
    exact abs_le.mpr ⟨by linarith [hx.1,ht.1], by linarith [hx.2,ht.2]⟩
  · filter_upwards [eventually_ge_atTop 4] with n hn
    let _ : NeZero n := ⟨by omega⟩
    intro x _ t ht
    rw [hg hn, add_zero]
    exact fieldDrift_remainder hh hw J β hn (hc hn) m Y x ht
  · filter_upwards [eventually_ge_atTop 4] with n hn
    let _ : NeZero n := ⟨by omega⟩
    rw [hg hn]
    exact fun x => (fieldDrift_hasDerivAt hh hw J β hn (hc hn) m Y x).differentiableAt

end Kpz.Yangian.Periodic
