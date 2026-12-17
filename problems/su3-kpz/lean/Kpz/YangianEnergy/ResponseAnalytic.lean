import Kpz.YangianEnergy.MomentAnalytic

/-!
# Analyticity of susceptibility and currents

The spin and current responses use the same zero-free pressure disk
as the first moment. Their insertions are products of extensive
observables on a chain of cells.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast

namespace Kpz.Yangian

open Kpz.ThermalState Kpz.ThermalHierarchy


open Kpz.Setting Periodic
open scoped Matrix.Norms.L2Operator


open Filter Topology Cells

namespace RationalSquare

variable {N d : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ)

theorem response_analytic (p : Probe) (x y : Flows) :
    AnalyticOnNhd ℝ (fun t : ℝ => Q.response v p (x+t • y)) Set.univ := by
  refine analytic_line ?_ x y
  intro X Y
  let m := p.width + width X + width Y + 1
  let _ : NeZero m := ⟨by unfold m; omega⟩
  have hx : width X ≤ m := by unfold m; omega
  have hy : width Y ≤ m := by unfold m; omega
  have hp : p.width ≤ m := by unfold m; omega
  let q := (spinTerm (V.act v) (V.act_herm v) m).bond
  let J := (Q.probeTerm v p hp).bond
  let A (n : ℕ) : Obs (d^m) (n*1) :=
    if hl : 4 ≤ n*1 then
      let _ : NeZero (n*1) := ⟨by omega⟩
      ((m*(n*1):ℕ):ℝ)⁻¹ • (hamiltonian hl q * hamiltonian hl J)
    else 0
  have he : Geometric (Set.Icc (-(1/4)) (1/4)) (Q.responseCurve v m p X Y) := by
    obtain ⟨C,r,hC,hr,hr',ht⟩ := (Q.response_geometric v hp hx hy).1
    refine ⟨C,r,hC,hr,hr',?_⟩
    filter_upwards [ht] with n hn s hs
    exact hn s ⟨by linarith [hs.1],by linarith [hs.2]⟩
  let f := fun n => Q.responseCurve v m p X Y (n*1)
  have hf : f = Q.responseCurve v m p X Y := by ext; simp [f]
  refine ring_analytic (k := 1) (A := A) (Q.localTerm hx).bond_herm (Q.localTerm hy).bond_herm
    (fun h => Q.cell_commute hx hy h) (D := ‖q‖*‖J‖) (by positivity) 2 ?_ (f := f)
    (R := 1/4) (by norm_num) ?_ (by rwa [hf]) ?_
  · filter_upwards [eventually_ge_atTop 4] with n hn
    let _ : NeZero n := ⟨by omega⟩
    have hl : 4 ≤ n*1 := by omega
    have ht : 1 ≤ ((m*(n*1):ℕ):ℝ) := by exact_mod_cast Nat.mul_pos (NeZero.pos m) (NeZero.pos _)
    unfold A
    rw [dite_eq_left hl, norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    refine (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ ht)).trans ?_
    exact (norm_mul_le ..).trans ((mul_le_mul (ring_norm hl q) (ring_norm hl J)
      (norm_nonneg _) (by positivity)).trans_eq (by push_cast; ring))
  · intro n _ hl s
    unfold A f
    rw [Q.responseCurve_eq v hp hx hy hl, fieldDrift, tilt_hamiltonian, dite_eq_left hl,
      gibbs_real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, div_eq_inv_mul]
  · intro s hs
    rw [hf]
    exact Q.response_curve_limit v hp hx hy (by linarith)

theorem susceptibility_analytic (x y : Flows) :
    AnalyticOnNhd ℝ (fun t : ℝ => Q.susceptibility v (x+t • y)) Set.univ :=
  Q.response_analytic v .spin x y

theorem drift_analytic (c x y : Flows) :
    AnalyticOnNhd ℝ (fun t : ℝ => Q.drift v c (x+t • y)) Set.univ :=
  Q.response_analytic v (.current c) x y

end RationalSquare
end Kpz.Yangian
