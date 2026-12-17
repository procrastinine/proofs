import Kpz.YangianBoundary.ImaginaryWindow

/-!
# Connected correlations throughout the thermal strip

A local insertion may be placed anywhere on either side of the cut.
The estimate needs a bound on the length of the insertion's support,
but no such bound on the other observable.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.Lax Kpz.Setting Kpz.CurrentBound
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalState.FiniteRange

variable {d n w r p a b t : ℕ} [NeZero d] {K v : ℝ}
    {A B : Fin n → Obs d n} {X Y : Obs d n}

def Sides (a b p : ℕ) (X Y : Obs d n) : Prop :=
  (p = b ∧ Before a X ∧ After b Y) ∨ (p = a ∧ After b X ∧ Before a Y)

variable (hA : FiniteRange A w K) (hB : FiniteRange B w K)
    (he : Agree p w A B) (hv : |v| ≤ 1)
    (D : Buffer (limitCost w K))

include hA hB he hv

theorem patch_decay (hxy : Sides a b p X Y) (hb : b ≤ n) (ht : a + 4*t ≤ b) :
    ‖connected (∑ i, A i) 1 (patchTime w p A B v Y t) X‖ * D.q^t ≤
      D.coeff * (limitCost w K * ‖Y‖ * limitCost w K) * ‖X‖ := by
  have hl := patch_bound hA hB he hv Y t
  have := D.coeff_pos
  rcases hxy with ⟨rfl,ha,hy⟩ | ⟨rfl,hx,hy⟩
  · have hs := patch_after hA hB hb hy v t
    rw [connected_swap _ _ (commute_separate ha (hs.weaken (by omega))).symm]
    refine (hA.decay D ha hs (by omega) (by omega)).trans ?_
    rw [mul_right_comm D.coeff]
    gcongr
  · have hs := patch_before hA hB (by omega : p ≤ n) hy v t
    exact (hA.decay D hs hx hb (by omega)).trans (by gcongr)

theorem strip_decay (hxy : Sides a b p X Y) (hb : b ≤ n) (ht : a + 4*t ≤ b)
    (hc : Commute (∑ i, B i) Y) :
    ‖connected (∑ i, A i) 1 (imaginary (∑ i, A i) v Y) X‖ * D.q^t ≤
      (4+D.coeff) * limitCost w K ^ 2 * ‖X‖ * ‖Y‖ := by
  let H := ∑ i, A i
  let V := imaginary H v Y
  let Z := patchTime w p A B v Y t
  let M := limitCost w K
  have hp : p ≤ n := by rcases hxy with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> omega
  have hz : ‖V-Z‖ ≤ 2 * M^2 * ‖Y‖ * (1/2)^t := patch_error hA hB he hv hp hc t
  have hq := D.qpos
  have hs : ‖connected H 1 (V-Z) X‖ * D.q^t ≤ 4 * M^2 * ‖X‖ * ‖Y‖ := by
    calc
      _ ≤ 2 * ‖V-Z‖ * ‖X‖ * D.q^t :=
        mul_le_mul_of_nonneg_right (norm_connected H _ hA.total_herm _ _) (by positivity)
      _ ≤ 2 * (2 * M^2 * ‖Y‖ * (1/2)^t) * ‖X‖ * D.q^t := by gcongr
      _ = 4 * M^2 * ‖X‖ * ‖Y‖ * (D.q^t * (1/2)^t) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (D.power_le_two _)
  rw [connected_sub_left] at hs
  have h := norm_sub_le_norm_sub_add_norm_sub (connected H 1 V X) (connected H 1 Z X) 0
  rw [sub_zero,sub_zero] at h
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ D.q^t)).trans ?_
  rw [add_mul]
  exact (add_le_add hs (patch_decay hA hB he hv D hxy hb ht)).trans_eq (by unfold M; ring)

end Kpz.ThermalState.FiniteRange
