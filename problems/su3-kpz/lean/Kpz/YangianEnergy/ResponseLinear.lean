import Kpz.YangianEnergy.ResponseLimit

/-!
# Linearity in the flow generating the current

The current is linear in the Hamiltonian, even when evaluated in the
Gibbs state of a different flow. Taking a common sequence of rings
preserves this identity and fixes the microscopic normalization of
the drift and the susceptibility.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast

namespace Kpz.Yangian

open Kpz.ThermalState Kpz.ThermalHierarchy

open Periodic Filter Topology

namespace RationalSquare

variable {N d L m : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ) (p : Probe) (x : Flows)

lemma ringResponse_add (c b : Flows) (L : ℕ) :
    Q.ringResponse v (.current (c+b)) x L =
      Q.ringResponse v (.current c) x L + Q.ringResponse v (.current b) x L := by
  by_cases hL : L = 0
  · simp [ringResponse,hL]
  let _ : NeZero L := ⟨hL⟩
  rw [ringResponse_eq, ringResponse_eq, ringResponse_eq]
  simp only [extensive, read, currentAt, cutCurrent, contribution, map_add, ad_apply,
    Matrix.add_mul, Matrix.mul_add, add_sub_add_comm, smul_add, sum_add_distrib, gibbs_add,
    Complex.add_re, add_div]

lemma ringResponse_smul (c : Flows) (t : ℝ) (L : ℕ) :
    Q.ringResponse v (.current (t • c)) x L = t * Q.ringResponse v (.current c) x L := by
  by_cases hL : L = 0
  · simp [ringResponse,hL]
  let _ : NeZero L := ⟨hL⟩
  have he : Q.extensive v L (.current (t • c)) = (t:ℂ) • Q.extensive v L (.current c) := by
    unfold extensive
    rw [Finset.smul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [read, read, currentAt, currentAt, cutCurrent, cutCurrent, Finset.smul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [contribution, contribution, map_smul, ← Complex.coe_smul, ad_apply, ad_apply,
      Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, smul_comm]
  rw [ringResponse_eq, ringResponse_eq, he, Matrix.mul_smul, gibbs_smul,
    Complex.re_ofReal_mul, mul_div_assoc]

variable [NeZero d]

def drift : Flows →ₗ[ℝ] (Flows → ℝ) where
  toFun c := Q.response v (.current c)
  map_add' c b := by
    ext x
    have h := (Q.response_factorial v (.current c) x).add (Q.response_factorial v (.current b) x)
    exact tendsto_nhds_unique (Q.response_factorial v (.current (c+b)) x)
      (h.congr (fun n => (Q.ringResponse_add v x c b _).symm))
  map_smul' t c := by
    ext x
    have h := (Q.response_factorial v (.current c) x).const_mul t
    exact tendsto_nhds_unique (Q.response_factorial v (.current (t • c)) x)
      (h.congr (fun n => (Q.ringResponse_smul v x c t _).symm))

def susceptibility := Q.response v .spin

theorem extensive_zero [NeZero L] :
    gibbs (Q.flow L x) 1 (Q.extensive v L p) = 0 := by
  cases p with
  | spin => exact gibbs_charge (Q.flow_spin x) v 1
  | current c => exact gibbs_totalCurrent (Q.flow_spin x) (Q.flowDensity_spin c) v 1

theorem read_zero [NeZero L] (hp : p.width ≤ L) (hx : width x ≤ L) (j : Fin L) :
    gibbs (Q.flow L x) 1 (Q.read v p j) = 0 := by
  have he := Q.extensive_zero (L := L) v p x
  rw [Q.read_mean v p hp (Q.translation_flow hx) 1 j] at he
  exact (mul_eq_zero.mp he).resolve_left (by exact_mod_cast NeZero.ne L)

theorem ringResponse_local [NeZero L] (hp : p.width ≤ L) (hx : width x ≤ L) (j : Fin L) :
    Q.ringResponse v p x L = (gibbs (Q.flow L x) 1 (charge (V.act v) * Q.read v p j)).re := by
  rw [ringResponse_eq, Q.read_product v p hp (Q.translation_flow hx) (translation_charge _) 1 j,
    Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne L))

end RationalSquare
end Kpz.Yangian
