import Kpz.ThermalTransport.RightMass
import Kpz.ThermalState.BlockFreshRight

/-!
# Rightward absorption and reverse errors

When the same tracial absorption inequality applies to the increasing
list of sites of the reverse sweep, summing over the renewal intervals
from the opposite end proves exponential decay. No reflection symmetry
of the bond is imposed.
-/

noncomputable section
open Matrix Filter Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound
  Kpz.ThermalState Kpz.ThermalState.Block
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalTransport
open Auxiliary

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {d r : ℕ} [NeZero d] (η : Bond d) (β : ℝ) {R : Gate α d} {C c L : ℝ}

theorem right_decay (ha : SuffixDecay R C c L) (hc : 0 < c)
    (hL : 0 < L) (A : Matrix α α ℂ) :
    ∃ c' K : ℝ, 0 < c' ∧ 0 < K ∧ ∀ n,
      thermal η β (Auxiliary.residual (rightRegister R A (n+1))) ≤ K * Real.exp (-c' * (n+1)) := by
  let D := (Fintype.card α:ℝ)^2
  have hD : 1 ≤ D :=
    one_le_pow₀ (by exact_mod_cast Fintype.card_pos (α := α))
  obtain ⟨k,hk,hs⟩ := exists_run C hc hL hD
  obtain ⟨c',K,hc',hK,h⟩ := fresh_decay_right η β (rightMass R A) hD hk
    (show 0 < ‖A‖^2 + 1 by positivity) (fun _ _ => rightMass_bounds R _ A)
    (fun _ _ P Q hp _ hq hq' => rightMass_gap R P Q A hp hq hq')
    (fun _ Q hq _ => (rightMass_run R Q ha k A hq).trans
      (mul_le_mul_of_nonneg_right hs (square_nonneg _ _ hq)))
  refine ⟨c'/2,Real.sqrt K,by positivity,by positivity,fun n => ?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  have h' := h (n+1)
  rw [rightMass,square,average_apply,freeState_eval,Nat.cast_add,Nat.cast_one] at h'
  rw [thermal_sq,free,gibbs_joint,mul_pow,Real.sq_sqrt hK.le,sq,← Real.exp_add,
    show -(c'/2) * ((n:ℝ)+1) + -(c'/2) * (n+1) = -c' * (n+1) by ring]
  exact h'

variable (R)

/-- Sum over matrix units after k+1 fresh sites on the right. -/
def reverseStep (k : ℕ) :=
  ∑ a, ∑ b, correctionBound η (β/2)^4 *
    thermal η β (Auxiliary.residual (rightRegister R (Matrix.single a b 1) (k+1)))

omit [Nonempty α] in
theorem reverseStep_nonneg (k : ℕ) : 0 ≤ reverseStep η β R k :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (by positivity) (thermal_nonneg _ _ _)

def reverseWeight (k : ℕ) := ((k:ℝ)+1) * reverseStep η β R k

omit [Nonempty α] in
theorem reverseWeight_nonneg (k : ℕ) : 0 ≤ reverseWeight η β R k :=
  mul_nonneg (by positivity) (reverseStep_nonneg _ _ _ _)

def reverseTail (b : ℕ) := ∑' k, reverseWeight η β R (k+b)

omit [Nonempty α] in
theorem reverseTail_nonneg (b : ℕ) : 0 ≤ reverseTail η β R b :=
  tsum_nonneg fun _ => reverseWeight_nonneg _ _ _ _

omit [Nonempty α] in
theorem reverseTail_limit : Tendsto (reverseTail η β R) atTop (𝓝 0) :=
  tendsto_sum_nat_add (reverseWeight η β R)

variable {R}

theorem reverseWeight_summable (ha : SuffixDecay R C c L) (hc : 0 < c)
    (hL : 0 < L) : Summable (reverseWeight η β R) := by
  have he (a b : α) : Summable (fun k : ℕ => ((k:ℝ)+1) *
      thermal η β (Auxiliary.residual (rightRegister R (Matrix.single a b 1) (k+1)))) := by
    obtain ⟨c',K,hc',_,h⟩ := right_decay η β ha hc hL (Matrix.single a b 1)
    have hs := summable_pow_mul_geometric_of_norm_lt_one 1 (r := Real.exp (-c'))
      (by rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_lt_one_iff]; exact neg_lt_zero.mpr hc')
    apply (((summable_nat_add_iff 1).mpr hs).mul_left K).of_nonneg_of_le
      (fun _ => mul_nonneg (by positivity) (thermal_nonneg _ _ _)) ?_
    intro k
    refine (mul_le_mul_of_nonneg_left (h k) (by positivity : (0:ℝ) ≤ k+1)).trans_eq ?_
    rw [← Real.exp_nat_mul,Nat.cast_add,Nat.cast_one,pow_one,mul_comm (-c')]
    ring
  have hs := summable_sum (s := Finset.univ) fun a _ =>
    summable_sum (s := Finset.univ) fun b _ =>
      (he a b).mul_left (correctionBound η (β/2)^4)
  refine hs.congr fun k => ?_
  simp only [reverseWeight,reverseStep,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

variable {η β}

omit [Nonempty α] in
theorem reverseStep_limit (hs : Summable (reverseWeight η β R)) :
    Tendsto (reverseStep η β R) atTop (𝓝 0) :=
  (Summable.of_nonneg_of_le (reverseStep_nonneg _ _ _) (fun k =>
    le_mul_of_one_le_left (reverseStep_nonneg _ _ _ k) (by simp : (1:ℝ) ≤ k+1))
    hs).tendsto_atTop_zero

theorem backward_fresh {v : Loc d} (hv : Supported v r) (k : ℕ) :
    thermal η β (Auxiliary.residual (backwards R (boxMatrix (k+1+r) v))) ≤
      ‖boxMatrix r v‖ * reverseStep η β R k := by
  let m := k+1+(2*r+1)
  let n := 2*(k+1+r)+1
  have hm : m+(k+1)=n := by unfold m n; omega
  let X := toMat (-(↑(k+1+r):ℤ)) m (v:Hs d)
  have hx : ‖X‖ ≤ ‖boxMatrix r v‖ := by
    unfold X m
    rw [box_pad hv (k+1)]
    exact Experiment.norm_padL_le le_rfl _ _
  have he : boxMatrix (k+1+r) v = padL d 0 n 0 m X := by
    rw [← Bond.padL_shift 0 (-(↑(k+1+r):ℤ)),zero_add,padL_apply,Nat.cast_zero,add_zero]
    unfold X
    rw [emb_eq_of_mem (HL_mono (Iv_subset (by omega)
      (by unfold m; push_cast; omega)) hv)]
    rfl
  have hg : backwards R (boxMatrix (k+1+r) v) =
      extendRight R n (k+1) (backwards R X) := by
    rw [he,backwards,backwards,extendRight_full R _ hm.le,pad_site,hm,R.Uk_eq_Ug]
  have hn : ‖backwards R X‖ ≤ ‖boxMatrix r v‖ := by
    have h := sweep_norm (U := (R.Ug (r := m))ᴴ)
      (by rw [Matrix.conjTranspose_conjTranspose,R.Ug_unitary.2]) (siteHom α _ X)
    rw [Matrix.conjTranspose_conjTranspose] at h
    exact h.trans ((norm_siteHom _ _).trans hx)
  rw [hg]
  exact (extendRight_bound R η β (n := 2*(k+1+r)) hm.le (backwards R X)).trans
    (mul_le_mul_of_nonneg_right hn (reverseStep_nonneg _ _ _ _))

end Kpz.ThermalTransport
