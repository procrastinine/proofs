import Kpz.ThermalRegister.CurrentEntry
import Kpz.Profile.CoherentFrame

/-!
# Register moments on the remaining sites

We estimate the moments against a register weight in operator norm and
a register observable in normalized Hilbert--Schmidt norm. Removing the
first available site and using the exact weight update gives a geometric
bound. Subtracting the empty product before the estimate gives the
corresponding bound on the error.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open Kpz.ThermalVertex Kpz.ThermalCurrent.Sparse
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalRegister.Response

variable {N d n : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {V : Rep G (Fin d)} {i : Fin n} {M : Joint α d n} {E : Finset (Fin n)}

open Kpz.Profile (normalizedHS normalizedHS_nonneg normalizedHS_sq norm_tauA_mul_le)

variable (R : Gate α d) (Z H : Mat α)

def moment (E : Finset (Fin n)) : Obs d n :=
  vertexMoment (pass R E (auxHom α _ Z)) H

lemma empty :
    moment R Z H (∅ : Finset (Fin n)) = ntr (H * Z) • 1 := by
  rw [moment,pass_empty,vertexMoment_apply,← map_mul,auxHom_apply]
  ext i j
  simp only [ptrA,kronecker_apply,ntr,trace,diag_apply,Matrix.smul_apply,smul_eq_mul,
    ← Finset.sum_mul,mul_assoc]

lemma next (hi : ∀ j ∈ E, i < j) :
    moment R Z H (insert i E) = moment R Z H E +
      ∑ p : Index d, physical i p * moment R Z (weight R p H) E := by
  have hn : i ∉ E := fun h => lt_irrefl i (hi i h)
  have he := delta R H (fresh_pass R Z hn)
  rw [vertexDelta_apply,vertexMoment_apply,Matrix.mul_sub,ptrA_sub',← vertexMoment_apply,
    ← vertexMoment_apply,← pass_next R hi] at he
  exact sub_eq_iff_eq_add'.mp he

def charge (R : Gate α d) := 2 * ‖R.R - 1‖

def rate (R : Gate α d) := (Fintype.card (Index d) : ℝ) * charge R

lemma charge_nonneg : 0 ≤ charge R := by unfold charge; positivity
lemma rate_nonneg : 0 ≤ rate R :=
  mul_nonneg (Nat.cast_nonneg _) (charge_nonneg _)

variable [Nonempty α] [NeZero d]

lemma hs_le (H : Mat α) : normalizedHS H ≤ ‖H‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg H)
  rw [normalizedHS_sq,sq]
  exact (Complex.re_le_norm _).trans ((norm_trace _).trans
    ((norm_mul_le _ _).trans_eq (by rw [l2_opNorm_conjTranspose])))

lemma norm_ntr_mul (H Z : Mat α) : ‖ntr (H*Z)‖ ≤ ‖H‖ * normalizedHS Z :=
  (norm_tauA_mul_le H Z).trans (mul_le_mul_of_nonneg_right (hs_le H) (normalizedHS_nonneg _))

lemma weight_norm (p : Index d) : ‖weight R p H‖ ≤ charge R * ‖H‖ := by
  refine (Turn.ad_bound _ _).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (norm_entry _ _ _) (by norm_num : (0:ℝ) ≤ 2))
    ((norm_mul_le _ _).trans ?_) (norm_nonneg _) (charge_nonneg _))
  apply mul_le_of_le_one_right (norm_nonneg _)
  exact (norm_entry _ _ _).trans_eq (by rw [l2_opNorm_conjTranspose,norm_unitary R.unit_left])

lemma cost (E : Finset (Fin n)) (B : ℝ) (hb : 0 ≤ B)
    (h : ∀ H, ‖moment R Z H E‖ ≤ ‖H‖ * B) :
    ‖∑ p : Index d, physical i p * moment R Z (weight R p H) E‖ ≤ rate R * ‖H‖ * B := by
  have hx (p : Index d) : ‖physical i p * moment R Z (weight R p H) E‖ ≤ charge R * ‖H‖ * B :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (physical_norm i p)).trans
      ((h _).trans (mul_le_mul_of_nonneg_right (weight_norm R H p) hb)))
  exact (norm_sum_le_of_le _ fun p _ => hx p).trans_eq
    (by rw [sum_const,nsmul_eq_mul,card_univ,rate]; ring)

theorem bound (E : Finset (Fin n)) :
    ‖moment R Z H E‖ ≤ ‖H‖ * (normalizedHS Z * (1 + rate R)^E.card) := by
  have hz := normalizedHS_nonneg Z
  have hr := rate_nonneg R
  induction E using Finset.induction_on_min generalizing H with
  | empty =>
    rw [empty,norm_smul,norm_one,mul_one,card_empty,pow_zero,mul_one]
    exact norm_ntr_mul _ _
  | insert i E hi ih =>
    rw [next R Z H hi, card_insert_of_notMem (fun h => lt_irrefl i (hi i h)),pow_succ]
    exact (norm_add_le _ _).trans ((add_le_add (ih H)
      (cost R Z H E _ (by positivity) ih)).trans_eq (by ring))

theorem error (E : Finset (Fin n)) :
    ‖moment R Z H E - ntr (H * Z) • 1‖ ≤
      ‖H‖ * normalizedHS Z * ((1 + rate R)^E.card - 1) := by
  have hz := normalizedHS_nonneg Z
  have hr := rate_nonneg R
  induction E using Finset.induction_on_min with
  | empty => rw [empty,sub_self,norm_zero,card_empty,pow_zero,sub_self,mul_zero]
  | insert i E hi ih =>
    rw [next R Z H hi,add_sub_right_comm,card_insert_of_notMem
      (fun h => lt_irrefl i (hi i h)),pow_succ]
    exact (norm_add_le _ _).trans ((add_le_add ih
      (cost R Z H E _ (by positivity) (fun X => bound R Z X E))).trans_eq (by ring))

end Kpz.ThermalRegister.Response

