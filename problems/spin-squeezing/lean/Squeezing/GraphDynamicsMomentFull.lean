module

public import Squeezing.GraphDynamicsMomentTail

@[expose] public section

/-!
# Transferring the moment bounds to the full Hamiltonian
-/

noncomputable section
namespace Squeezing.GraphDynamics
open ChainOperators GraphSpin GuardHilbert HybridCasimir
open Mixed Velocity GraphEnergy
open scoped InnerProductSpace

variable {N L p k l m : ℕ} {R C U a b : ℝ} {A : Op N} {x : Space N}

theorem shifted_power_global (hR : 0 ≤ R) (p : ℕ) (v : Space N) :
    ‖((shifted N R)^p) v‖ ≤ ((N:ℝ)+R)^p * ‖v‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [shifted_power_norm,mul_pow,←resolution v,Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have he : k ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  gcongr

theorem Controlled.moment_leak (h : Controlled A R C) (hc : Coercive A L R a b)
    (ha : 0 < a) (hb : 0 ≤ b) (hx : Below 0 x) (p : ℕ)
    (hr : 2 * momentBase C a b * (R+2*p) ≤ ((L-1:ℕ):ℝ)+R) (t : ℝ) :
    ‖(A-restrict A L) (propagator (restrict A L) t x)‖ ≤
      escape N p R C (1/2) * ‖x‖ := by
  let y := propagator (restrict A L) t x
  let z := (A-restrict A L) y
  have hy : Below L y := (hx.mono (Nat.zero_le L)).propagate A t
  have hh := h.moment_overlap hc ha hb hx (edge_source h.band (hy.off A)) p hr t
  change ‖⟪cut N L (A z),y⟫_ℂ‖ ≤ _ at hh
  rw [hy.leak_identity h.symm (z:=z) rfl] at hh
  have hn := (cut_norm L (A z)).trans (h.global z)
  change ‖z‖ ≤ _
  by_cases hz : z = 0
  · rw [hz,norm_zero]
    exact mul_nonneg (escape_nonneg _ _ (zero_le_one.trans h.radius) h.scale
      (by norm_num)) (norm_nonneg _)
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
  calc
    _ = (⟪z,z⟫_ℂ).re := by rw [Ward.norm_square,sq]
    _ ≤ _ := ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans hh
    _ ≤ (1/2:ℝ)^p * (10*C*(N+R)*‖z‖) * ‖x‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by positivity)) (norm_nonneg _)
    _ = _ := by rw [escape]; ring

theorem Controlled.moment_trajectory (h : Controlled A R C) (hc : Coercive A L R a b)
    (ha : 0 < a) (hb : 0 ≤ b) (hx : Below 0 x) (p : ℕ)
    (hr : 2 * momentBase C a b * (R+2*p) ≤ ((L-1:ℕ):ℝ)+R) (t : ℝ) :
    ‖propagator (restrict A L) t x - propagator A t x‖ ≤
      |t| * (escape N p R C (1/2) * ‖x‖) :=
  compare_flow h.symm (h.moment_leak hc ha hb hx p hr) t

theorem Controlled.moment_transfer (h : Controlled A R C) (hc : Coercive A L R a b)
    (ha : 0 < a) (hb : 0 ≤ b) (hx : Below 0 x) (p : ℕ) (t : ℝ) {z : ℝ}
    (ht : ‖propagator (restrict A L) t x - propagator A t x‖ ≤ z * ‖x‖) :
    ‖((shifted N R)^p) (propagator A t x)‖ ≤
      ((momentBase C a b * (R+2*p))^p + ((N:ℝ)+R)^p * z) * ‖x‖ := by
  have hR := zero_le_one.trans h.radius
  have he := (shifted_power_global hR p _).trans (mul_le_mul_of_nonneg_left ht (by positivity))
  rw [map_sub,norm_sub_rev] at he
  apply (norm_le_norm_sub_add _ (((shifted N R)^p) (propagator (restrict A L) t x))).trans
  exact (add_le_add he (h.moment_bound hc ha hb hx p t)).trans_eq (by ring)

theorem Controlled.moment_full (h : Controlled A R C) (hc : Coercive A L R a b)
    (ha : 0 < a) (hb : 0 ≤ b) (hx : Below 0 x) (m p : ℕ)
    (hr : 2 * momentBase C a b * (R+2*m) ≤ ((L-1:ℕ):ℝ)+R) (t : ℝ) :
    ‖((shifted N R)^p) (propagator A t x)‖ ≤
      ((momentBase C a b * (R+2*p))^p +
        ((N:ℝ)+R)^p * (|t| * escape N m R C (1/2))) * ‖x‖ :=
  h.moment_transfer hc ha hb hx p t (by rw [mul_assoc]; exact h.moment_trajectory hc ha hb hx m hr t)

end Squeezing.GraphDynamics
