import Kpz.ThermalTransport.RegisterRun
import Kpz.ThermalTransport.FreshCut
import Kpz.ThermalState.BlockFresh

/-!
# Thermal rows and cuts from tracial absorption

Every fixed gate with tracial absorption has exponential register decay
on free Gibbs intervals at every real inverse temperature. Between
successful runs of singleton blocks the total cost is bounded by the
square of the register dimension, independently of the interval length.
This argument needs no invariant register state. Its rate can depend on
the individual gate.
-/

noncomputable section
open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound
  Kpz.ThermalState Kpz.ThermalState.Block Kpz.Yangian Filter
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalTransport
open Auxiliary

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {d : ℕ} [NeZero d] (η : Bond d) (β : ℝ) {R : Gate α d} {C c L : ℝ}

theorem exists_run (C : ℝ) (hc : 0 < c) (hL : 0 < L) {D : ℝ} (hD : 1 ≤ D) :
    ∃ k : ℕ, 1 ≤ k ∧ (C * Real.exp (-(c*k/L)))^2 ≤ 1/(2*D) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-(c/L))).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos hc hL)))
  have h' := (h.const_mul C).pow 2
  rw [mul_zero,zero_pow (by decide : 2 ≠ 0)] at h'
  have h0 : 0 < D := lt_of_lt_of_le zero_lt_one hD
  obtain ⟨k,hk,hl⟩ := ((eventually_ge_atTop 1).and
    (h'.eventually (gt_mem_nhds (show 0 < 1/(2*D) by positivity)))).exists
  refine ⟨k,hk,?_⟩
  change (C * Real.exp (-(c/L)) ^ k)^2 < _ at hl
  rw [← Real.exp_nat_mul,show (k:ℝ) * -(c/L) = -(c*k/L) by ring] at hl
  exact hl.le

/-- Even if the incoming physical sites are correlated, the register
error decays exponentially in a free Gibbs interval. -/
theorem register_decay (ha : R.Absorbs C c L) (hc : 0 < c) (hL : 0 < L)
    (A : Matrix α α ℂ) :
    ∃ c' K : ℝ, 0 < c' ∧ 0 < K ∧ ∀ n,
      thermal η β (residual (registerSweep R A (n+1))) ≤ K * Real.exp (-c' * (n+1)) := by
  let D := (Fintype.card α:ℝ)^2
  have hD : 1 ≤ D :=
    one_le_pow₀ (by exact_mod_cast Fintype.card_pos (α := α))
  obtain ⟨k,hk,hs⟩ := exists_run C hc hL hD
  obtain ⟨c',K,hc',hK,h⟩ := fresh_decay η β (Auxiliary.mass R A) hD hk
    (show 0 < ‖A‖^2 + 1 by positivity) (fun _ _ => mass_bounds R _ A)
    (fun _ _ P Q hp hp' hq _ => mass_gap R P Q A hp hp' hq)
    (fun _ Q hq _ => (mass_run R Q ha k A hq).trans
      (mul_le_mul_of_nonneg_right hs (square_nonneg _ _ hq)))
  refine ⟨c'/2,Real.sqrt K,by positivity,by positivity,fun n => ?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  have h' := h (n+1)
  rw [Auxiliary.mass,square,average_apply,freeState_eval,Nat.cast_add,Nat.cast_one] at h'
  rw [thermal_sq,free,gibbs_joint,mul_pow,Real.sq_sqrt hK.le,sq,← Real.exp_add,
    show -(c'/2) * ((n:ℝ)+1) + -(c'/2) * (n+1) = -c' * (n+1) by ring]
  exact h'

/-- Summability for every gate with tracial absorption, at any temperature. -/
theorem fresh_of_absorbs (ha : R.Absorbs C c L) (hc : 0 < c) (hL : 0 < L) :
    Fresh η β R := by
  intro a b
  obtain ⟨c',K,hc',_,h⟩ := register_decay η β ha hc hL (Matrix.single a b 1)
  refine Summable.of_nonneg_of_le (fun _ => thermal_nonneg _ _ _) h ?_
  have he (n : ℕ) : Real.exp (-c' * ((n:ℝ)+1)) = Real.exp (-c') ^ n * Real.exp (-c') := by
    rw [← Real.exp_nat_mul,← Real.exp_add]; congr 1; ring
  simp_rw [he]
  exact ((summable_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc'))).mul_right _).mul_left _

variable {η β}

/-- Sutherland's relation, an absorbing tracial gate, and local charge
conservation suffice to realize a thermal isometric row with its cut. -/
theorem cut_of_absorbs (G : GibbsLimit η β) (hs : SuthGate R η)
    (ha : R.Absorbs C c L) (hc : 0 < c) (hL : 0 < L)
    {Q : Matrix α α ℂ} {q : One d} (hη : η.Conserves q) (hp : 0 < G.susceptibility q)
    (hg : Commute R.R (auxHom α (Fin d) Q + siteHom α (Fin d) q)) :
    ∃ C : G.PhysicalCut q, (∀ x, ‖C.T x‖ = ‖x‖) ∧
      (∀ a, Tendsto (fun n => G.form.embed (finiteSweep R a n)) atTop (𝓝 (C.T (G.form.embed a)))) ∧
      Tendsto (fun n => (((Real.sqrt (G.susceptibility q))⁻¹:ℝ):ℂ) •
        G.form.embed (finiteRegister R Q n)) atTop (𝓝 C.b) := by
  obtain ⟨T⟩ := Train.of_gate hs
  exact (fresh_of_absorbs η β ha hc hL).physicalCut T G hη hp hg

end Kpz.ThermalTransport
