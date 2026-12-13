module

public import Quench.Three.TorusLimit

/-!
# The first exponentially small correction in a long cylinder
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three

open Real Matrix Spectral Spatial

variable {a b t L : ℝ} {ι : Type*} {N : ι → ℕ} {f : Filter ι}

theorem excited_convergence (ha : 0 < a) :
    Tendsto (fun n : ℕ => excitedTrace Colour normalization (2*π/15) n a) atTop
      (𝓝 (exp (4*π/15*a) * (scaledHeat a - 1))) := by
  have h := ((torus_all ha).sub (vacuum_limit.const_mul a).rexp).const_mul (exp (a*(2*π/15)))
  have he : exp (4*π/15*a) * (scaledHeat a - 1) =
      exp (a*(2*π/15)) * (torusLimit a - exp (a*(2*π/15))) := by
    rw [scaledHeat,mul_sub,mul_sub,← mul_assoc,← exp_add,← exp_add,mul_one,
      show 4*π/15*a + -(2*π/15)*a = a*(2*π/15) by ring,
      show a*(2*π/15) + a*(2*π/15) = 4*π/15*a by ring]
  rw [he]
  exact h.congr fun n => by
    rw [excitedTrace,neg_mul,neg_mul,mul_neg]

/-- Both the scale of the first excitation and its colour multiplicity
are visible after the infinite-size limit has been taken. -/
theorem heat_lead :
    Tendsto (fun a => exp (4*π/15*a) * (scaledHeat a - 1)) atTop (𝓝 2) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [isolated.limit_weight calibrated bounded_heat doublet (half_pos hε),
    eventually_gt_atTop 0] with a h ha
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  exact le_of_tendsto ((excited_convergence ha).dist tendsto_const_nhds)
    (h.mono fun n hn => by simpa only [Real.dist_eq,Nat.cast_ofNat] using hn.le)

theorem heat_asymptotic : Tendsto scaledHeat atTop (𝓝 1) := by
  have h := (heat_lead.div_atTop (tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (show 0 < 4*π/15 by positivity)))).add_const 1
  rw [zero_add] at h
  exact h.congr fun a => by
    simp only [Function.comp_apply,id_eq,mul_div_cancel_left₀ _ (exp_pos _).ne',sub_add_cancel]

theorem log_torus_asymptotic :
    Tendsto (fun a => log (torusLimit a) - 2*π/15*a) atTop (𝓝 0) := by
  have h := heat_asymptotic.log one_ne_zero
  rw [log_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with a ha
  rw [scaledHeat,log_mul (exp_pos _).ne' (torusLimit_pos ha).ne',log_exp,neg_mul,
    neg_add_eq_sub]

end Quench.Potts.Three
end
