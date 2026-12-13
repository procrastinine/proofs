module

public import Squeezing.WeakAxisMinimumLimits

@[expose] public section

/-!
# Exact crossover on the square root time scale

A finite nonzero limit of the rescaled shear gives a finite nonzero
contrast. Both covariance eigenvalues are then determined to the
precision needed for the optimized cost.
-/

noncomputable section
namespace Squeezing.WeakAxis
namespace Minimum
open ChainOperators Conjecture Mixed MixedNoise OAT CubicTime PairNoise
  GraphCost Parity GraphSpin.Angle
open Velocity (translate translate_sub translate_smul)
open Filter
open scoped Topology InnerProductSpace

variable {n : ℕ → ℕ} {H : ∀ k, Op (n k+2)} {a δ t z : ℕ → ℝ}
  {κ c b : ℝ}


theorem crossover_identity (hx : 0 < κ) :
    let m := Real.exp (-κ^2/2)
    let y := m*κ
    let d := (1-Real.exp (-2*κ^2))/2-y^2
    d/(m^2*(d+y^2)) = Real.exp (κ^2)*(1-κ^2/Real.sinh (κ^2)) := by
  dsimp only
  have h₁ : (1-Real.exp (-2*κ^2))/2 = Real.exp (-κ^2)*Real.sinh (κ^2) := by
    rw [Real.sinh_eq,←mul_div_assoc,mul_sub,←Real.exp_add,←Real.exp_add,
      neg_add_cancel,Real.exp_zero,show -κ^2 + -κ^2 = -2*κ^2 by ring]
  have h₂ : Real.exp (-κ^2/2)^2 = Real.exp (-κ^2) := by
    rw [sq,←Real.exp_add,show -κ^2/2 + -κ^2/2 = -κ^2 by ring]
  rw [sub_add_cancel,h₁,mul_pow,h₂,Real.exp_neg]
  have hh : 0 < Real.sinh (κ^2) :=
    lt_trans (sq_pos_of_pos hx) (Real.self_lt_sinh_iff.mpr (sq_pos_of_pos hx))
  have he := Real.exp_pos (κ^2)
  field_simp

theorem Protocol.collapse (p : Protocol n H a δ) (hx : 0 < κ)
    (ht : Tendsto (fun k => (a k*t k/2)/Real.sqrt (particles (n k))) atTop (𝓝 κ)) :
    Tendsto (fun k => magnetization (quench (H k) (t k))) atTop (𝓝 (Real.exp (-κ^2/2))) ∧
    Tendsto (fun k => cost (quench (H k) (t k))) atTop
      (𝓝 (Real.exp (κ^2)*(1-κ^2/Real.sinh (κ^2)))) := by
  have h₀ : ∀ᶠ k in atTop, 0 < a k*t k/2 := by
    filter_upwards [ht.eventually_const_lt hx] with k hk
    simpa only [zero_mul] using (lt_div_iff₀ (Real.sqrt_pos.mpr (size_pos _))).mp hk
  have h₁ := bounded_window p.size (ht.eventually_le_const (lt_add_one κ))
  have he := error_small p.size p.error p.nn (h₀.mono fun _ h => h.le) h₁
  have hr := p.sample (p.positive_time (h₀.mono fun _ h => h.le))
  have hm := Diffusive.polarization_limit p.size ht 1
  rw [one_mul] at hm
  have hb := normalized_shear p.size ht ht
  rw [mul_comm κ] at hb
  have hv := Diffusive.determinant_limit p.size (h₀.mono fun _ h => h.ne') ht 1
  have hd := Diffusive.finite_positive one_ne_zero hx.ne'
  simp only [one_pow,one_mul] at hv hd
  obtain ⟨hm',_,hd',hy'⟩ := transfer_limits hr he hd.le hm hb hv
  have hc := cost_from_moments (Real.exp_pos _).ne' (by positivity)
    (hr.mono fun _ hk => hk.compare.centered) (particles_top p.size) hm' hy' hd'
  exact ⟨hm',by rw [←crossover_identity hx]; exact hc⟩

end Minimum
end Squeezing.WeakAxis
