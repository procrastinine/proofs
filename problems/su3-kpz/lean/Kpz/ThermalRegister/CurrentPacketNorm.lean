import Kpz.ThermalCurrent.VertexQuadraticPairSeries
import Kpz.ThermalRegister.CurrentSingle
import Kpz.ThermalRegister.CurrentBlock
import Kpz.ThermalVertex.HilbertTrace

/-!
# The spin pairing in normalized Hilbert--Schmidt norm

Applying the Schwarz inequality before the partial trace turns
the two factors of the suffix into a single sweep of its square.
The resulting estimate is uniform in the register dimension.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open Kpz.ThermalVertex Kpz.ThermalCurrent.Sparse
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalRegister.Response

variable {N d n : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {V : Rep G (Fin d)} {i : Fin n} {M : Joint α d n} {E : Finset (Fin n)}

open Kpz.ThermalState.Block Filter Topology
open scoped MatrixOrder ComplexOrder

variable [NeZero d] {η : Bond d} {h : Two d} {σ β : ℝ} {v y : Fin N → ℝ}
open Kpz.Profile (normalizedHS normalizedHS_nonneg)
open Kpz.ThermalCurrent.Quadratic
variable {s : ℕ} {h₀ u : ℝ} {W : Obs d n} {P : Quadratic V α s h₀}
    {Q ρ : Mat α} {L : Law} {z : ℂ}


open Kpz.Profile (normalizedHS_sq norm_tauA_mul_le)
open Kpz.ThermalTransport

variable [Nonempty α]

omit [NeZero d] [Nonempty α] in
lemma square_trace (X H : Mat α) :
    ‖ntr (H * (Xᴴ*X))‖ ≤ ‖H‖ * normalizedHS X ^ 2 := by
  rw [← Matrix.mul_assoc,sq,← mul_assoc]
  refine (norm_tauA_mul_le (H*Xᴴ) X).trans
    (mul_le_mul_of_nonneg_right ?_ (normalizedHS_nonneg _))
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (normalizedHS_nonneg _))
  rw [normalizedHS_sq,mul_pow,normalizedHS_sq]
  exact (ms_mul_left le_rfl Xᴴ).trans_eq (by rw [ms_star]; rfl)

lemma square_bound (R : Gate α d) (X H : Mat α) (E : Finset (Fin n)) :
    ‖moment R (Xᴴ*X) H E‖ ≤ ‖H‖ * (normalizedHS X ^ 2 * (1+rate R)^E.card) := by
  have hr := rate_nonneg R
  induction E using Finset.induction_on_min generalizing H with
  | empty =>
    rw [empty,norm_smul,norm_one,mul_one,card_empty,pow_zero,mul_one]
    exact square_trace _ _
  | insert i E hi ih =>
    rw [next R _ H hi, card_insert_of_notMem (fun h => lt_irrefl i (hi i h)),pow_succ]
    exact (norm_add_le _ _).trans ((add_le_add (ih H)
      (cost R _ H E _ (by positivity) ih)).trans_eq (by ring))

omit [NeZero d] in
lemma mixed_schwarz {W : Obs d n} (hp : 0 ≤ W) (hn : ntr W = 1)
    (A B : Joint α d n) :
    normalizedHS (contract W (Aᴴ * B)) ^ 2 ≤ ‖A‖^2 * (ntr (contract W (Bᴴ * B))).re := by
  have hu : ‖Aᴴ‖ ≤ ‖A‖ := (l2_opNorm_conjTranspose _).le
  have hs := sandwich_mono (upper_sq hu) B
  rw [← Matrix.mul_assoc,← conjTranspose_mul,Matrix.mul_assoc,Matrix.mul_smul,
      Matrix.mul_one,Matrix.smul_mul] at hs
  have hm := (contract_schwarz hp hn _).trans (contract_mono hp hs)
  rw [← Complex.coe_smul,map_smul] at hm
  rw [normalizedHS_sq]
  have he := (ThermalState.trace_mono hm).1
  rw [trace_smul,smul_eq_mul,Complex.re_ofReal_mul] at he
  change (ntr _).re ≤ _
  rw [re_ntr_eq,re_ntr_eq,mul_left_comm (‖A‖^2)]
  exact mul_le_mul_of_nonneg_left he (by positivity)

theorem sweep_square (R : Gate α d) (X : Mat α) {W : Obs d n}
    (hp : 0 ≤ W) (hn : ntr W = 1) :
    (ntr (contract W ((registerSweep R X n)ᴴ * registerSweep R X n))).re ≤
      normalizedHS X ^ 2 * (1+rate R)^n := by
  rw [← register_star,← register_mul,contract_ntr]
  refine (Complex.re_le_norm _).trans ((state_estimate hp hn _).trans ?_)
  have h := square_bound R X 1 (univ : Finset (Fin n))
  rw [sweep_identity,vertexMoment_apply,map_one,Matrix.one_mul,norm_one,one_mul,
    card_univ,Fintype.card_fin] at h
  exact h

theorem sweep_pair (R : Gate α d) (X ρ : Mat α) {W : Obs d n}
    (hp : 0 ≤ W) (hn : ntr W = 1) (A : Joint α d n) :
    ‖ntr (ρ * contract W (Aᴴ * registerSweep R X n))‖ ≤
      ‖ρ‖ * (‖A‖ * (normalizedHS X * (1+rate R)^n)) := by
  have hz := normalizedHS_nonneg X
  have hr := rate_nonneg R
  refine (norm_ntr_mul ..).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow]
  refine (mixed_schwarz hp hn _ _).trans (mul_le_mul_of_nonneg_left
    ((sweep_square R X hp hn).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))) (sq_nonneg _))
  have h : 1 ≤ (1+rate R)^n := one_le_pow₀ (by linarith)
  nlinarith

end Kpz.ThermalRegister.Response

