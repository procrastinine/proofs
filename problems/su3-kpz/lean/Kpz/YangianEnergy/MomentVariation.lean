import Kpz.YangianEnergy.Moment

/-!
# First variations of the physical boundary observable

With exponentially small errors in the ring length, a polynomial
bound on the Taylor remainder is enough to justify differentiation.
The field inserted by a variation of the Hamiltonian commutes with it,
so the derivative is an ordinary connected expectation.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast

namespace Kpz.Yangian

open Kpz.ThermalState Kpz.ThermalHierarchy


open Kpz.Setting Periodic
open scoped Matrix.Norms.L2Operator


open Cells Filter Topology
namespace RationalSquare

variable {N d n m : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ) {x y : Flows}

theorem moment_zero : Q.moment v 0 = 0 := by
  refine tendsto_nhds_unique (Q.moment_factorial v 0) (tendsto_const_nhds.congr'
    (Eventually.of_forall fun n => ?_))
  let _ : NeZero n.factorial := ⟨(Nat.factorial_pos n).ne'⟩
  dsimp only
  rw [Q.ringMoment_explicit v _ rfl, map_zero]
  have gz (A : ChainOp d (n.factorial*32)) : gibbs 0 1 A = ntr A := by
    simp [gibbs, partition, weight, ntr, div_eq_inv_mul]
  rw [gz, crossing, ntr_separate (segmentSpin_before _ _ _) (segmentSpin_after _ _ _)]
  simp only [segmentSpin, ntr_sum, ntr_loc, V.ntr_act, sum_const_zero, zero_mul, Complex.zero_re]

variable [NeZero m] (hx : width x ≤ m) (hy : width y ≤ m)
include hx hy

theorem momentCurve_hasDerivAt [NeZero n] (s : ℝ) :
    HasDerivAt (Q.momentCurve v m x y n)
      (-(connected (tilt (Q.flow (m*(n*32)) x) 1 (Q.flow (m*(n*32)) y) s) 1
        (Q.flow (m*(n*32)) y)
        (crossing (V.act v) (m*(n*12)) (m*(n*16)) (m*(n*20)))).re) s := by
  have hm := Nat.le_mul_of_pos_right m (NeZero.pos (n*32))
  rw [show Q.momentCurve v m x y n = _ from funext (Q.momentCurve_eq v)]
  exact tilt_real_deriv 1 (Q.flow_herm x) (Q.flow_herm y)
    (Q.flow_commute (hx.trans hm) (hy.trans hm)) _ s

theorem momentCurve_remainder [NeZero n] (s : ℝ) {t : ℝ} (ht : 0 < t) :
    |Q.momentCurve v m x y n (s+t) - Q.momentCurve v m x y n s -
      t * deriv (Q.momentCurve v m x y n) s| ≤
      (6 * (32 * ‖(Q.localTerm hy).bond‖)^2 * (‖V.act v‖ * m * 32)^2) * (n:ℝ)^4 * t^2 := by
  have hm := Nat.le_mul_of_pos_right m (NeZero.pos (n*32))
  have he := tilt_remainder 1 (Q.flow_herm x) (Q.flow_herm y)
    (Q.flow_commute (hx.trans hm) (hy.trans hm))
    (crossing (V.act v) (m*(n*12)) (m*(n*16)) (m*(n*20))) (L := 1) (by simp) s ht
  simp only [div_one] at he
  rw [(Q.momentCurve_hasDerivAt v hx hy s).deriv, Q.momentCurve_eq, Q.momentCurve_eq]
  refine he.trans ?_
  calc
    _ ≤ 6 * (((n*32:ℕ):ℝ) * ‖(Q.localTerm hy).bond‖)^2 *
        (‖V.act v‖ * ((m*(n*32):ℕ):ℝ))^2 * t^2 := by
      gcongr
      · exact Q.flow_norm hy (by have := NeZero.pos n; omega)
      · exact crossing_norm ..
    _ = _ := by push_cast; ring

theorem moment_geometric_deriv :
    let f := Q.momentCurve v m x y
    Geometric (Set.Ioo (-(1/2)) (1/2)) f ∧
    Geometric (Set.Ioo (-(1/2)) (1/2)) (fun n => deriv (f n)) ∧
    (∀ᶠ n : ℕ in atTop, Differentiable ℝ (f n)) := by
  have h := Q.moment_geometric v hx hy
  refine ⟨?_, h.derivative (fun x t => x+t) ?_
    (K := 6 * (32 * ‖(Q.localTerm hy).bond‖)^2 * (‖V.act v‖ * m * 32)^2)
    (by positivity) 4 ?_, ?_⟩
  · obtain ⟨C,ρ,hC,hp,hr,he⟩ := h
    refine ⟨C,ρ,hC,hp,hr,?_⟩
    filter_upwards [he] with n hn x hx
    exact hn x ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro x hx t ht
    exact ⟨by linarith [hx.1,ht.1], by linarith [hx.2,ht.2]⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    let _ : NeZero n := ⟨by omega⟩
    intro x _ t ht
    rw [add_zero]
    exact Q.momentCurve_remainder v hx hy x ht
  · filter_upwards [eventually_ge_atTop 1] with n hn
    let _ : NeZero n := ⟨by omega⟩
    exact fun x => (Q.momentCurve_hasDerivAt v hx hy x).differentiableAt

theorem moment_derivative_limit :
    Tendsto (fun n => deriv (Q.momentCurve v m x y n) 0) atTop
      (𝓝 (direction (Q.moment v) x y)) := by
  obtain ⟨hf,hg,hd⟩ := Q.moment_geometric_deriv v hx hy
  exact hf.deriv_limit isOpen_Ioo hg (hd.mono fun _ hn s _ => hn s)
    (u := fun s => Q.moment v (x+s • y))
    (fun s hs => Q.moment_curve_limit v hx hy (abs_le.mpr
      ⟨by linarith [hs.1], by linarith [hs.2]⟩)) (by constructor <;> norm_num)

omit hx hy [NeZero m] in
theorem moment_hasDerivAt (x y : Flows) :
    HasDerivAt (fun s : ℝ => Q.moment v (x+s • y)) (direction (Q.moment v) x y) 0 := by
  let m := width x + width y + 1
  let _ : NeZero m := ⟨by unfold m; omega⟩
  have h₁ : width x ≤ m := by unfold m; omega
  have h₂ : width y ≤ m := by unfold m; omega
  obtain ⟨hf,hg,hd⟩ := Q.moment_geometric_deriv v h₁ h₂
  have he := hf.hasDerivAt isOpen_Ioo hg (hd.mono fun _ hn s _ => hn s)
    (x := 0) (by constructor <;> norm_num)
  rw [(Q.moment_derivative_limit v h₁ h₂).limUnder_eq] at he
  refine he.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (show (-1:ℝ)<0 by norm_num) one_pos] with s hs
  exact (Q.moment_curve_limit v h₁ h₂ (abs_le.mpr ⟨hs.1.le,hs.2.le⟩)).limUnder_eq.symm

end RationalSquare
end Kpz.Yangian
