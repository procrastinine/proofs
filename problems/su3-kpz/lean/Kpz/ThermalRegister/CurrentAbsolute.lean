import Kpz.ThermalRegister.CurrentIsotype

/-!
# Absolute convergence of the complete suffix response

The stationary weighted norm is equivalent to the ordinary
Hilbert--Schmidt norm with constants independent of the register
dimension. A renewal estimate gives absolute convergence of the
observable-valued series and a uniform bound in normalized norm.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open Kpz.ThermalVertex Kpz.ThermalCurrent.Sparse
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalRegister.Response

variable {N b d n : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {V : Rep G (Fin b)} {i : Fin n} {M : Joint α d n} {E : Finset (Fin n)}

open Kpz.ThermalState.Block Filter Topology
open scoped MatrixOrder ComplexOrder

variable [NeZero d] {η : Bond d} {h : Two d} {σ β : ℝ} {v y : Fin N → ℝ}
open Kpz.Profile (normalizedHS normalizedHS_nonneg)
open Kpz.ThermalCurrent.Quadratic
variable {s : ℕ} {h₀ u : ℝ} {W : Obs d n} {P : Quadratic V α s h₀} {F : P.Register d u}
    {Q ρ : Mat α} {L : Law} {z : ℂ}

variable [Nonempty α] {S : Scale (Z η β)}
    (hQ : Q ∈ P.isotype)
    (H : F.Equilibrium η β (law η β S) ρ)
    (hN : 0 < N) (hv : 0 < V.cT) (hr : Rapid V s h₀ u)


omit [Nonempty α] in
lemma read_hs (x : P.Space ρ) : hn (H.read x) ≤ 2 * ‖x‖ := by
  nlinarith [(H.read_norm x).1,hn_nonneg (H.read x),norm_nonneg x]

lemma lift_bound (x : P.isotype) :
    ‖P.realize H.bounds x‖ ≤ 2 * Real.sqrt (Fintype.card α) * ‖x.val‖ := by
  have hp : 0 < Real.sqrt (Fintype.card α) := by positivity
  have hnorm : hn x.val ≤ ‖x.val‖ * Real.sqrt (Fintype.card α) := (div_le_iff₀ hp).mp (hs_le _)
  have hh := (H.read_norm (P.realize H.bounds x)).2
  rw [H.read_repr] at hh
  refine le_trans (b := 2*hn x.val) ?_ ?_
  · nlinarith [hn_nonneg x.val,norm_nonneg (P.realize H.bounds x)]
  · exact (mul_le_mul_of_nonneg_left hnorm (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

def liftedIncoming (n : ℕ) : P.Space ρ :=
  P.realize H.bounds ⟨_,incoming_mem H.conserved hQ β (law η β S) n⟩

def liftedSuffix (n : ℕ) : P.Space ρ :=
  P.realize H.bounds ⟨_,suffix_mem H.conserved hQ β n⟩

lemma read_incoming (n : ℕ) :
    H.read (liftedIncoming hQ H n) = incoming η β (law η β S) F.R Q n :=
  H.read_repr _

omit [Nonempty α] in
lemma read_output (n : ℕ) :
    H.read (liftedSuffix hQ H n) = suffix η β F.R Q n :=
  H.read_repr _

theorem lifted_source_bound :
    Summable (fun n => ‖liftedIncoming hQ H n‖) ∧
      (∑' n, ‖liftedIncoming hQ H n‖) ≤
        2 * Real.sqrt (Fintype.card α) * ((law η β S).c⁻¹ * ‖Q‖) := by
  have hs := incoming_bound η β (law η β S) F.R Q
  have hh (n : ℕ) : ‖liftedIncoming hQ H n‖ ≤ 2 * Real.sqrt (Fintype.card α) *
      ‖incoming η β (law η β S) F.R Q n‖ :=
    lift_bound H ⟨_,incoming_mem H.conserved hQ β (law η β S) n⟩
  have hu := hs.1.mul_left (2 * Real.sqrt (Fintype.card α))
  have ht := hu.of_nonneg_of_le (fun _ => norm_nonneg _) hh
  refine ⟨ht,(ht.tsum_le_tsum hh hu).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hs.2 (by positivity)

include hN hv hr

theorem lifted_suffix_bound :
    Summable (fun n => ‖liftedSuffix hQ H n‖) ∧
      (∑' n, ‖liftedSuffix hQ H n‖) ≤ Quadratic.cost V (law η β S) * u^2 *
        (2 * Real.sqrt (Fintype.card α) * ((law η β S).c⁻¹ * ‖Q‖)) := by
  have hu : 0 < u^2 := sq_pos_of_pos (by linarith [hr.large,width_pos s P.pos])
  have hd := Quadratic.cost_pos hv (law η β S)
  have hs := lifted_source_bound hQ H
  have ht := (suffix_solves hQ H hN hv hr).absolute hu hd hs.1
  exact ⟨ht.1,ht.2.trans (mul_le_mul_of_nonneg_left hs.2 (mul_pos hd hu).le)⟩

include hQ H in
theorem suffix_summable :
    Summable (suffix η β F.R Q) := by
  have hs := (lifted_suffix_bound hQ H hN hv hr).1
  have ht := hs.of_norm.hasSum.mapL H.read.toContinuousLinearMap
  exact (ht.congr_fun fun n => (read_output hQ H n).symm).summable

include hQ H in
theorem suffix_hs :
    Summable (fun n => normalizedHS (suffix η β F.R Q n)) ∧
      (∑' n, normalizedHS (suffix η β F.R Q n)) ≤
        4 * Quadratic.cost V (law η β S) * u^2 * ((law η β S).c⁻¹ * ‖Q‖) := by
  have ht := lifted_suffix_bound hQ H hN hv hr
  have hp : 0 < Real.sqrt (Fintype.card α) := by positivity
  have hh (n : ℕ) : normalizedHS (suffix η β F.R Q n) ≤
      2 / Real.sqrt (Fintype.card α) * ‖liftedSuffix hQ H n‖ := by
    rw [← read_output hQ H n,normalizedHS,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (read_hs H _) hp.le
  have hu := ht.1.mul_left (2 / Real.sqrt (Fintype.card α))
  have hs := hu.of_nonneg_of_le (fun _ => normalizedHS_nonneg _) hh
  refine ⟨hs,(hs.tsum_le_tsum hh hu).trans ?_⟩
  rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left ht.2 (by positivity : 0 ≤ 2 / Real.sqrt (Fintype.card α)))
    |>.trans_eq (by field_simp; ring)

end Kpz.ThermalRegister.Response
