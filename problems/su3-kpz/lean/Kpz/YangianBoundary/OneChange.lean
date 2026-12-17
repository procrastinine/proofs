import Kpz.YangianBoundary.Inhomogeneous
import Kpz.ThermalState.Sensitivity

/-!
# The effect of a local change in an inhomogeneous interaction

For a local perturbation the change in any expectation is an exact
connected correlation against the ratio of the Gibbs weights. Its
normalization is controlled by the inverse ratio.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.Lax Kpz.Setting Kpz.CurrentBound
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalState

namespace FiniteRange

variable {d n w p g t : ℕ} [NeZero d] {K : ℝ}
    {A B : Fin n → Obs d n}

/-- A test observable separated from the centre of a perturbation. -/
def Far (p g : ℕ) (X : Obs d n) : Prop :=
  (∃ a, Before a X ∧ a + g ≤ p) ∨ (∃ b, After b X ∧ p + g ≤ b ∧ b ≤ n)

omit [NeZero d] in
theorem ratio (A B : Fin n → Obs d n) (hw : 1 ≤ w) (hp : p ≤ n) :
    gibbs (∑ i, B i) 1 (relative w p A B 1 n) =
      partition (∑ i, A i) 1 / partition (∑ i, B i) 1 := by
  rw [gibbs, relative_full A B hw hp, ← Matrix.mul_assoc, trace_mul_cycle,
    weight_neg_mul, Matrix.one_mul]
  rfl

variable (hA : FiniteRange A w K) (hB : FiniteRange B w K) (hp : p ≤ n)
    (he : Agree p w A B)

include hA hB hp

theorem change (X : Obs d n) :
    gibbs (∑ i, A i) 1 X - gibbs (∑ i, B i) 1 X =
      connected (∑ i, B i) 1 X (relative w p A B 1 n) *
        gibbs (∑ i, A i) 1 (relative w p B A 1 n) := by
  have ha := partition_ne_zero _ 1 hA.total_herm
  have hb := partition_ne_zero _ 1 hB.total_herm
  have hy : gibbs (∑ i, B i) 1 (X * relative w p A B 1 n) =
      trace (weight (∑ i, A i) 1 * X) / partition (∑ i, B i) 1 := by
    rw [gibbs, relative_full A B hA.positive hp, ← Matrix.mul_assoc X, ← Matrix.mul_assoc,
      trace_mul_cycle, ← Matrix.mul_assoc, weight_neg_mul, Matrix.one_mul, trace_mul_comm]
  rw [connected, hy, ratio A B hA.positive hp, ratio B A hB.positive hp, gibbs, gibbs]
  field_simp

include he

theorem local_change (D : Buffer (limitCost w K)) {X : Obs d n}
    (hx : Far p g X) (ht : 4*t ≤ g) :
    ‖connected (∑ i, B i) 1 X (restore w p A B 1 t)‖ * D.q^t ≤
      D.coeff * ‖X‖ * limitCost w K := by
  have hr := restore_local hA hB hp 1 t
  have hh := relative_bound hA hB he (by norm_num : |(1:ℝ)| ≤ 1) (count w n t)
  have hc := D.coeff_pos
  rcases hx with ⟨a,ha,hl⟩ | ⟨b,hb,hl,hu⟩
  · refine (hB.decay D ha hr.1 (by omega) (t := t) (by omega)).trans ?_
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  · rw [connected_swap _ _ (commute_separate hr.2 (hb.weaken (by omega))).symm]
    refine (hB.decay D hr.2 hb hu (t := t) (by omega)).trans ?_
    rw [mul_right_comm D.coeff]
    exact mul_le_mul_of_nonneg_left hh (by positivity)

theorem change_bound (D : Buffer (limitCost w K)) {X : Obs d n}
    (hx : Far p g X) (ht : 4*t ≤ g) :
    ‖gibbs (∑ i, A i) 1 X - gibbs (∑ i, B i) 1 X‖ * D.q^t ≤ D.change * ‖X‖ := by
  let E := relative w p A B 1 n
  let F := restore w p A B 1 t
  let H := ∑ i, B i
  let M := limitCost w K
  have hq := D.qpos
  have hm : 0 < M := one_pos.trans_le D.one_le
  have hd : ‖E-F‖ ≤ M * (1/2)^t := by
    rw [norm_sub_rev]
    exact restore_error hA hB he (by norm_num) _
  have hs : ‖connected H 1 X (E-F)‖ * D.q^t ≤ 2 * ‖X‖ * M := by
    calc
      _ ≤ 2 * ‖X‖ * ‖E-F‖ * D.q^t := mul_le_mul_of_nonneg_right
          (norm_connected _ _ hB.total_herm _ _) (by positivity)
      _ ≤ 2 * ‖X‖ * (M * (1/2)^t) * D.q^t := by gcongr
      _ = 2 * ‖X‖ * M * (D.q^t * (1/2)^t) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (D.power_le_two _)
  have hs' : ‖connected H 1 X E‖ * D.q^t ≤ 2 * ‖X‖ * M + D.coeff * ‖X‖ * M := by
    rw [connected_sub_second] at hs
    have hf := norm_add_le (connected H 1 X E - connected H 1 X F) (connected H 1 X F)
    rw [sub_add_cancel] at hf
    refine (mul_le_mul_of_nonneg_right hf (pow_nonneg hq.le _)).trans ?_
    rw [add_mul]
    exact add_le_add hs (local_change hA hB hp he D hx ht)
  have hr := (norm_gibbs_le _ (relative w p B A 1 n) 1 hA.total_herm).trans
    (relative_bound hB hA he.symm (by norm_num) _)
  rw [change hA hB hp, norm_mul, mul_right_comm]
  have hc := D.coeff_pos
  exact (mul_le_mul hs' hr (norm_nonneg _) (by positivity)).trans_eq
    (by unfold Buffer.change M; ring)

omit hA hB hp he [NeZero d] in
theorem one_change (hw : 1 ≤ w) (hk : 0 ≤ K) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ {d n : ℕ} [NeZero d] {A B : Fin n → Obs d n}, FiniteRange A w K →
      FiniteRange B w K → ∀ {p g : ℕ} {X : Obs d n}, p ≤ n → Agree p w A B → Far p g X →
      ‖gibbs (∑ i, A i) 1 X - gibbs (∑ i, B i) 1 X‖ ≤ C * ρ^g * ‖X‖ := by
  obtain ⟨D⟩ := buffer_exists (sufficient hw hk)
  have hp := D.qpos
  have hc := D.change_pos
  let r := Real.sqrt (Real.sqrt D.q)
  have hr : 1 < r := by
    have h : 1 < Real.sqrt D.q := by simpa using Real.sqrt_lt_sqrt (by norm_num) D.rate
    simpa [r] using Real.sqrt_lt_sqrt (by norm_num) h
  have hrp : 0 < r := one_pos.trans hr
  have hr4 : r^4 = D.q := by
    rw [show 4 = 2*2 from rfl, pow_mul]
    unfold r
    rw [Real.sq_sqrt (by positivity),Real.sq_sqrt hp.le]
  refine ⟨D.change * D.q,r⁻¹,by positivity,by positivity,inv_lt_one_of_one_lt₀ hr,?_⟩
  intro d n _ A B hA hB p g X hu he hx
  let t := g/4
  have hs := change_bound hA hB hu he D hx (show 4*t ≤ g by unfold t; omega)
  have hg : r^g ≤ D.q * D.q^t := by
    calc
      _ ≤ r^(4*(t+1)) := pow_le_pow_right₀ hr.le (by unfold t; omega)
      _ = _ := by rw [pow_mul,hr4,pow_succ']
  rw [inv_pow, ← div_eq_mul_inv,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hg (norm_nonneg _)).trans
    ((mul_left_comm _ _ _).le.trans ((mul_le_mul_of_nonneg_left hs hp.le).trans_eq (by ring)))

end FiniteRange
end Kpz.ThermalState
