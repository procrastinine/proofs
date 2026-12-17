import Kpz.ThermalFlow.MagnonState
import Kpz.ThermalFlow.MagnonTaylor
import Kpz.ThermalFlow.ScalarEnergy

/-!
# One-magnon energies of the original interaction

The periodic representative of the finite-range interaction and the
linear combination of charges differ by an explicit scalar. Thus every
allowed momentum on a sufficiently long ring yields two nonzero
eigenstates of the given Hamiltonian with the indicated energy difference.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open scoped Kronecker Fin.CommRing

namespace Kpz.Yangian.Magnon

open Periodic

variable {N d L n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {p F : One d} {κ : ℝ} {h : Two d}



open Filter Kpz.Fibre Kpz.ThermalHierarchy Range Kpz.ThermalState

variable [NeZero L] {k : ℝ}

/-- A fully polarized state and a one-flip state of momentum k with
energy difference ε. The states are written as matrices with a common
one-dimensional initial subspace. -/
def Excitation (A : ChainOp d L) (p F : One d) (k ε : ℝ) : Prop :=
  polarized p L ≠ 0 ∧ plane p F k L ≠ 0 ∧
    ∃ z : ℂ, A * polarized p L = z • polarized p L ∧
      A * plane p F k L = (z + (ε:ℂ)) • plane p F k L

/-- The exact band for a nearest-neighbor bond satisfying the local
test in one nonzero Lie direction. -/
theorem SimpleMode.exchange [NeZero d] (S : SimpleMode V p F κ) {σ : ℝ} {y : Fin N → ℝ}
    (hi : Invariant V h) (hh : hᴴ = h) (hy : y ≠ 0) (ht : Test V h σ (V.act y))
    (hL : 4 ≤ L) (hk : ph k L = 1) :
    Excitation (hamiltonian hL h) p F k (-σ * κ * (1 - Real.cos k)) := by
  have H := S.hopping hi hh (σ:=σ) (fun a => by
    simpa only [V.act_single] using Test.all hi hy ht (Pi.single a 1))
  have hc : Commute (hamiltonian hL h) (polarized p L) :=
    Commute.sum_left _ _ _ fun i _ => H.link_stable hL hh i
  apply simple_eigenstates S H hc
  rw [show -σ * κ * (1 - Real.cos k) = -2 * (σ * κ / 2) * (1 - Real.cos k) by ring,
    ← symbol_zero]
  apply plane_action hk
  intro j
  rw [H.hamiltonian hL hh j,kernel_zero,laplace_apply]
  simp only [Int.cast_one,Int.cast_zero,add_zero,zero_add,Int.cast_neg,sub_eq_add_neg]

variable [NeZero d] {m : ℕ} {A : Obs d (m+1)} (Q : RationalSquare V) {c : Flows}

theorem periodic_decomposition
    (he : Ends (fun L => interval (traceFree A) L - combination (Density Q) L c))
    (hw : width c ≤ m+1) (hL : m+1 ≤ L) :
    periodicSum L A = Q.flow L c + ((L:ℂ) * (ntr A - energyOffset Q c)) • 1 := by
  have ha : Ends (fun L => interval (traceFree A) L - interval (traceFree A) L) :=
    Ends.zero.congr (Eventually.of_forall fun _ => (sub_self _).symm)
  have h := periodic_expansion Q (traceFree_trace A) ha he hw hL
  rw [periodicSum_traceFree hL,sub_eq_iff_eq_add] at h
  rw [h,mul_sub,sub_smul]
  abel

lemma Hopping.commute_flow (H : Hopping Q.h8 p F κ) (hl : 4 * width c < L) :
    Commute (Q.flow L c) (polarized p L) := by
  rw [Q.flow_sum]
  refine Commute.sum_left _ _ _ fun i hi => ?_
  have hw := width_le.mp (show width c ≤ width c from le_rfl) i hi
  exact (H.commute_charge Q (n:=i) (by omega)).smul_left _

/-- For every allowed ring momentum, with a threshold independent of k. -/
def IsDispersion (A : Obs d (m+1)) (p F : One d) (ε : ℝ → ℝ) : Prop :=
  ∀ {L : ℕ} [NeZero L], 4 * (m+1) < L → ∀ k : ℝ, ph k L = 1 →
    Excitation (periodicSum L A) p F k (ε k)

theorem SimpleMode.measured (S : SimpleMode V p F κ)
    (he : Ends (fun L => interval (traceFree A) L - combination (Density Q) L c))
    (hw : width c ≤ m+1) : IsDispersion A p F (dispersion κ c) := by
  intro L _ hL k hk
  rw [periodic_decomposition Q he hw (by omega)]
  have hl : 4 * width c < L := by omega
  have H := S.bond Q
  exact simple_eigenstates S H ((H.commute_flow Q hl).add_left
    ((Commute.one_left _).smul_left _)) (by
      rw [← energy_eq,← flow_plane hk Q H hl]
      simp only [ad_apply,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
        Matrix.one_mul,Matrix.mul_one,add_sub_add_right_eq_sub])

end Kpz.Yangian.Magnon
