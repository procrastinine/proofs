import Kpz.YangianEnergy.OpenCut
import Kpz.ThermalState.PairError
import Kpz.ThermalState.Variance
import Kpz.ThermalTransport.Static

/-!
# Extensive variance in the open Gibbs state

The observable can include the periodic bond even though the Gibbs
state is open. All terms involving this one bond cost at most a
constant times the length. The remaining covariance matrix has
uniformly summable rows by exponential clustering.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Yangian Kpz.ThermalState
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.Yangian.Periodic

open Kpz.Setting Kpz.ThermalTransport
open scoped ComplexConjugate

variable {d n : ℕ} [NeZero d] {M β : ℝ} (hL : 4 ≤ n+1)

lemma internal_support (W : Two d) (i : Fin (n+1)) (hi : i ≠ Fin.last n) :
    Before (i.val+2) (link hL W i) ∧ After i.val (link hL W i) := by
  obtain ⟨k, rfl⟩ := Fin.eq_castSucc_of_ne_last hi
  rw [link_open, place_apply, Fin.val_castSucc]
  constructor <;> intro j hj <;> exact comm_padL (by omega) _ _ j (by omega) (by omega)

variable (η : Bond d) (B : Buffer M) (hβ : correctionBound η (β/2) ≤ M)
    {W : Two d} (hw : Wᴴ = W)
include hβ

lemma internal_decay (i j : Fin (n+1)) (hi : i ≠ Fin.last n) (hj : j ≠ Fin.last n)
    (hij : i ≤ j) :
    ‖connected (bondEnergy η univ) β (link hL W i) (link hL W j)‖ ≤
      B.q * (B.coeff * ‖W‖ * ‖W‖) * B.rho^(offset i j).natAbs := by
  have hp := B.coeff_pos
  apply B.unweight (by positivity)
  have he := finite_decay η univ B hβ ((internal_support hL W i hi).1)
    ((internal_support hL W j hj).2) (by omega) (t := (offset i j).natAbs/64)
    (by unfold offset; omega)
  exact he.trans (by gcongr <;> apply link_norm)

include hw

lemma internal_bound (i j : Fin (n+1)) (hi : i ≠ Fin.last n) (hj : j ≠ Fin.last n) :
    ‖connected (bondEnergy η univ) β (link hL W i) (link hL W j)‖ ≤
      B.q * (B.coeff * ‖W‖ * ‖W‖) * B.rho^(offset i j).natAbs := by
  rcases le_total i j with hij|hij
  · exact internal_decay hL η B hβ i j hi hj hij
  have he := covariance_conj _ (link hL W i) (link hL W j) β (bondEnergy_herm η univ)
  rw [covariance, covariance, link_star hL hw, link_star hL hw] at he
  rw [← Complex.norm_conj, he, show (offset i j).natAbs = (offset j i).natAbs by unfold offset; omega]
  exact internal_decay hL η B hβ j i hj hi hij

lemma full_bound (i j : Fin (n+1)) :
    ‖connected (bondEnergy η univ) β (link hL W i) (link hL W j)‖ ≤
      B.q * (B.coeff * ‖W‖ * ‖W‖) * B.rho^(offset i j).natAbs +
      (if i = Fin.last n then 2 * ‖W‖^2 else 0) +
      (if j = Fin.last n then 2 * ‖W‖^2 else 0) := by
  have hg : 0 ≤ B.q * (B.coeff * ‖W‖ * ‖W‖) * B.rho^(offset i j).natAbs := by
    have := B.qpos
    have := B.coeff_pos
    have := B.rho_pos
    positivity
  have he : ‖connected (bondEnergy η univ) β (link hL W i) (link hL W j)‖ ≤ 2 * ‖W‖^2 := by
    rw [sq, ← mul_assoc]
    exact (norm_connected _ _ (bondEnergy_herm η _) _ _).trans (by gcongr <;> apply link_norm)
  split
  · split <;> linarith [sq_nonneg ‖W‖]
  · next hi =>
      split
      · linarith
      · next hj => simpa using internal_bound hL η B hβ hw i j hi hj

def linearCost {M : ℝ} (B : Buffer M) (K : ℝ) :=
  B.q * (B.coeff * K * K) * geomMass B.rho + 4 * K^2

omit hβ hw [NeZero d] in
lemma linearCost_nonneg (K : ℝ) (hK : 0 ≤ K) : 0 ≤ linearCost B K := by
  have hq := B.qpos
  have hc := B.coeff_pos
  have hg := geomMass_nonneg B.rho_pos.le
  unfold linearCost
  positivity

omit hβ hw [NeZero d] in
lemma sum_seam (E : Fin (n+1) → Fin (n+1) → ℂ) {K R ρ : ℝ}
    (hk : 0 ≤ K) (hr : 0 ≤ ρ) (hs : ρ < 1)
    (he : ∀ i j, ‖E i j‖ ≤ K * ρ^(offset i j).natAbs +
      (if i = Fin.last n then R else 0) + (if j = Fin.last n then R else 0)) :
    ‖∑ i, ∑ j, E i j‖ ≤ (K * geomMass ρ + 2 * R) * (n+1 : ℕ) := by
  let Z (i : Fin (n+1)) := if i = Fin.last n then R else 0
  have hz : ∑ i, Z i = R := by simp [Z]
  have hb (i) : ‖∑ j, E i j‖ ≤ K * geomMass ρ + (n+1 : ℕ) * Z i + R := by
    refine (norm_sum_le_of_le _ (fun j _ => he i j)).trans ?_
    change (∑ j, (K * ρ^(offset i j).natAbs + Z i + Z j)) ≤ _
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hz, Finset.sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    gcongr
    exact sum_offset_pow hr hs _ _
  refine (norm_sum_le_of_le _ fun i _ => hb i).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum _ Z, hz, Finset.sum_const,
    Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
  ring

set_option maxHeartbeats 500000 in
theorem open_variance :
    ‖connected (bondEnergy η univ) β (hamiltonian hL W) (hamiltonian hL W)‖ ≤
      linearCost B ‖W‖ * (n+1 : ℕ) := by
  have hq := B.qpos
  have hc := B.coeff_pos
  have he := sum_seam (fun i j => connected (bondEnergy η univ) β (link hL W i) (link hL W j))
    (R := 2 * ‖W‖^2) (K := B.q * (B.coeff * ‖W‖ * ‖W‖)) (by positivity) B.rho_pos.le B.rho_lt
    (full_bound hL η B hβ hw)
  rw [hamiltonian, connected_sum_left]
  simp_rw [connected_sum_right]
  unfold linearCost
  rw [← mul_assoc (2:ℝ) 2, show (2:ℝ)*2=4 by norm_num] at he
  exact he

end Kpz.Yangian.Periodic
