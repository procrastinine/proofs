import Kpz.ThermalCurrent.VertexFlowNorm
import Kpz.ThermalCurrent.VertexPath

/-!
# Sparse sweeps versus exponential evolution

The comparison adds the local errors over the sites that are used.
A commutator bound for each pair controls the error of replacing
the ordered product by one exponential.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.ThermalTransport
open Kpz.ThermalTransport.Auxiliary
open scoped Matrix.Norms.L2Operator
namespace Kpz.ThermalCurrent.Turn

variable {τ : Type} [Fintype τ] [DecidableEq τ]
    {R X Y : Matrix τ τ ℂ}

variable [Nonempty τ] {n : ℕ} {G Z : Fin n → Matrix τ τ ℂ}
    {z : ℂ} {δ ε : ℝ}

variable (hg : ∀ i, Valid (G i)) (hz : ∀ i, (Z i)ᴴ = -Z i) (hu : ‖z‖ = 1)
    (hp : ∀ i, ‖G i - z • flow (Z i) 1‖ ≤ δ) (hε : 0 ≤ ε)
    (hc : ∀ i j, i ≠ j → ‖adM (Z j) (Z i)‖ ≤ ε)

include hg hz hu hp hε hc

theorem product_flow (E : Finset (Fin n)) :
    ‖product G E (Real.pi/2) - z^E.card • flow (∑ i ∈ E, Z i) 1‖ ≤
      (E.card:ℝ)*δ + (E.card:ℝ)^2*ε := by
  induction E using Finset.induction_on_min with
  | empty => simp [product,flow]
  | insert i E hi ih =>
    have hn : i ∉ E := fun h => (hi i h).false
    have hu' (j : ℕ) : ‖z^j‖ = 1 := by rw [norm_pow,hu,one_pow]
    have he := unit_mul_diff (U:=product G E (Real.pi/2)) (W:=z • flow (Z i) 1)
      (norm_unitary (hg i).2) (unit_phase_flow (hu' E.card) (skew_sum hz E))
    rw [product_next _ hi,at_half,card_insert_of_notMem hn,sum_insert hn,
      add_comm (Z i)]
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add (d:=(E.card:ℝ)*ε) (he.trans (add_le_add ih (hp i))) ?_).trans ?_)
    · rw [smul_mul_smul_comm,← pow_succ,← smul_sub,norm_smul,hu',one_mul,norm_sub_rev]
      exact (flow_add_bound (skew_sum hz E) (hz i)).trans (comm_sum_bound hn hc)
    · push_cast
      linarith [show 0 ≤ (E.card:ℝ)*ε by positivity]

theorem path_flow (E : Finset (Fin n)) (X : Matrix τ τ ℂ) :
    ‖path G E (Real.pi/2) X - (flow (∑ i ∈ E, Z i) 1)ᴴ * X * flow (∑ i ∈ E, Z i) 1‖ ≤
      2 * ‖X‖ * ((E.card:ℝ)*δ + (E.card:ℝ)^2*ε) := by
  have hu' : ‖z^E.card‖ = 1 := by rw [norm_pow,hu,one_pow]
  have he := unit_conj_diff (norm_unitary (product_unitary (Real.pi/2) hg E))
    (unit_phase_flow hu' (skew_sum hz E)) X
  rw [phase_conj hu'] at he
  exact he.trans (mul_le_mul_of_nonneg_left (product_flow hg hz hu hp hε hc E) (by positivity))

end Kpz.ThermalCurrent.Turn
