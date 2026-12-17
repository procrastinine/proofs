import Kpz.ThermalState.Geometry
import Kpz.Setting.OpenChain
import Kpz.LaxFamily.Group

/-!
# Rotational invariance of thermal expectations

For a Hamiltonian invariant under simultaneous rotations on every
bond, the open Gibbs state annihilates every local spin and every
spin current. The adjoint Casimir removes the need to choose a basis
in which an individual generator is off diagonal.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.Frobenius Interval
namespace Kpz.ThermalState
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
variable {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} [NeZero d] {η : Bond d} {h : Two d} {σ : ℝ}

theorem invariant_conserves (he : η.h = toCfg h) (hi : Invariant V h) (v : Fin N → ℝ) :
    η.Conserves (V.act v) := by
  have hc := congrArg toCfg (hi.act v)
  rw [toCfg_mul, toCfg_mul, toCfg_add, toCfg_kron_one, toCfg_one_kron, ← he] at hc
  exact hc

theorem invariant_conserves_basis (he : η.h = toCfg h) (hi : Invariant V h) (a : Fin N) :
    η.Conserves (V.T a) := by
  have hc := congrArg toCfg (hi a)
  rw [toCfg_mul, toCfg_mul, toCfg_add, toCfg_kron_one, toCfg_one_kron, ← he] at hc
  exact hc

omit [NeZero d] in
theorem total_ad (i : Fin n) (p q : One d) :
    adM (∑ j : Fin n, loc j p) (loc i q) = loc i (adM p q) := by
  rw [ad_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single i]
  · exact ad_loc i p q
  · intro j _ hji
    exact sub_eq_zero.mpr (loc_comm hji p q)
  · simp

theorem gibbs_total_ad (b : ℤ) (β : ℝ) (p : One d) (hc : η.Conserves p)
    (A : Matrix (Cfg d n) (Cfg d n) ℂ) :
    gibbs (η.HZ b n) β (adM (∑ i : Fin n, loc i p) A) = 0 := by
  rw [ad_apply, gibbs_sub, gibbs_cycle _ _ A β (η.HZ_comm_total hc b n), sub_self]

theorem gibbs_loc_ad (b : ℤ) (i : Fin n) (β : ℝ) (p q : One d) (hc : η.Conserves p) :
    gibbs (η.HZ b n) β (loc i (adM p q)) = 0 := by
  rw [← total_ad]
  exact gibbs_total_ad b β p hc _

/-- Every Lie generator has zero expectation on every site, including
the endpoints of an open chain. -/
theorem gibbs_loc_act (he : η.h = toCfg h) (hi : Invariant V h) (b : ℤ) (i : Fin n)
    (v : Fin N → ℝ) (β : ℝ) : gibbs (η.HZ b n) β (loc i (V.act v)) = 0 := by
  have hz : gibbs (η.HZ b n) β (loc i (V.cas (V.act v))) = 0 := by
    rw [Rep.cas, loc_sum, gibbs_sum]
    exact Finset.sum_eq_zero fun a _ => gibbs_loc_ad b i β (V.T a) _
      (invariant_conserves_basis he hi a)
  rw [V.cas_act, loc_smul, gibbs_smul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (Complex.ofReal_ne_zero.mpr G.Cadj_pos.ne')

theorem gibbs_loc_basis (he : η.h = toCfg h) (hi : Invariant V h) (b : ℤ) (i : Fin n)
    (a : Fin N) (β : ℝ) : gibbs (η.HZ b n) β (loc i (V.T a)) = 0 := by
  simpa only [V.act_single_smul, Complex.ofReal_one, one_smul] using
    gibbs_loc_act he hi b i (Pi.single a 1) β

/-- The local current has zero expectation because it is the time
derivative of a bounded finite-volume partial spin. -/
theorem gibbs_chainJ (he : η.h = toCfg h) (hi : Invariant V h) (v : Fin N → ℝ)
    (n : ℕ) (β : ℝ) : gibbs (chainH η n) β (chainJ η (V.act v) n) = 0 := by
  rw [← chain_current he hi v, current, gibbs_neg, gibbs_spinDeriv _ _ _ _ (Commute.refl _),
    neg_zero]

end Kpz.ThermalState
