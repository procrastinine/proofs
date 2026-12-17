import Kpz.ThermalTransport.ColourWeights

/-!
# A single block in the sum over pairs

Relative to a reference activity with total mass at most e, each
nonempty configuration on an ordinary block costs at least two small
factors. This remains true for a singleton by the extra traced-site
estimate. A block meeting a distinguished site costs only e.
-/

noncomputable section
open Finset Real

namespace Kpz.ThermalTransport.Difference

variable {ι : Type*} [DecidableEq ι] {S T b E : Finset ι}
    {q : ℝ} {l : ℕ}

def reference (l : ℕ) := (2*((l:ℝ)+1))⁻¹

def activity (l : ℕ) (q : ℝ) := 2*((l:ℝ)+1)*q

theorem reference_nonneg (l : ℕ) : 0 ≤ reference l := by unfold reference; positivity

theorem reference_le (l : ℕ) : reference l ≤ 1 := by
  rw [reference,inv_le_one₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) l]

theorem activity_nonneg (l : ℕ) (hq : 0 ≤ q) : 0 ≤ activity l q := by unfold activity; positivity

theorem activity_mul (l : ℕ) (q : ℝ) : activity l q * reference l = q := by
  unfold activity reference
  field_simp

omit [DecidableEq ι] in
theorem reference_sum (he : E.card ≤ l) :
    ∑ S ∈ E.powerset, ∑ T ∈ E.powerset, reference l^(S.card+T.card) ≤ exp 1 := by
  simp_rw [pow_add,← Finset.mul_sum,subset_sum]
  rw [← Finset.sum_mul,subset_sum,← pow_add]
  have hn := reference_nonneg l
  refine (pow_le_pow_left₀ (by positivity)
    (by linarith [add_one_le_exp (reference l)] : 1+reference l ≤ exp (reference l)) _).trans ?_
  rw [← exp_nat_mul,exp_le_exp,reference,← div_eq_mul_inv,div_le_iff₀ (by positivity),
    Nat.cast_add]
  have hc : (E.card:ℝ) ≤ l := by exact_mod_cast he
  linarith

theorem gain_two {C : Finset ι} (hd : Disjoint C b) (hs : S ⊆ b) (ht : T ⊆ b)
    (hp : ¬(S = ∅ ∧ T = ∅)) : 2 ≤ S.card + T.card + gains C S T [b] := by
  rw [gains,gains,singleGain,inter_eq_left.mpr hs,inter_eq_left.mpr ht]
  have h : 0 < S.card+T.card := by
    by_contra! h
    exact hp ⟨card_eq_zero.mp (by omega),card_eq_zero.mp (by omega)⟩
  split
  · omega
  · rename_i hh
    have hh' : S.card+T.card ≠ 1 := fun he => hh ⟨hd,he⟩
    omega

theorem local_pair (C b : Finset ι) (hs : S ⊆ b) (ht : T ⊆ b)
    (hq : 0 ≤ q) (ha : activity l q ≤ 1) (hd : Disjoint C b) :
    pairWeight q C [b] S T ≤ (if S = ∅ ∧ T = ∅ then 1 else 0) +
      activity l q^2 * reference l^(S.card+T.card) := by
  have hy := reference_nonneg l
  have hx := activity_nonneg l hq
  conv_lhs => rw [pairWeight,← activity_mul l q,mul_pow]
  by_cases hp : S = ∅ ∧ T = ∅
  · rw [ite_eq_left hp]
    exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hx ha)).trans
      ((pow_le_one₀ hy (reference_le _)).trans (le_add_of_nonneg_right (by positivity)))
  rw [ite_eq_right hp,zero_add]
  exact mul_le_mul (pow_le_pow_of_le_one hx ha (gain_two hd hs ht hp))
    (pow_le_pow_of_le_one hy (reference_le _) (by omega)) (by positivity) (sq_nonneg _)

theorem ordinary_block {C : Finset ι} (hd : Disjoint C b) (he : E ⊆ b)
    (hb : b.card ≤ l) (hq : 0 ≤ q) (ha : activity l q ≤ 1) :
    pairSum q C E [b] ≤ exp (activity l q^2 * exp 1) := by
  have hsum : ∑ S ∈ E.powerset, ∑ T ∈ E.powerset,
      (if S = ∅ ∧ T = ∅ then (1:ℝ) else 0) = 1 := by
    rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
    · simp
    · exact fun A _ h => sum_eq_zero fun _ _ => ite_eq_right (fun hh => h hh.1)
  calc
    _ ≤ ∑ S ∈ E.powerset, ∑ T ∈ E.powerset, ((if S = ∅ ∧ T = ∅ then 1 else 0) +
        activity l q^2 * reference l^(S.card+T.card)) := by
      refine sum_le_sum fun S hS => sum_le_sum fun T hT => ?_
      exact local_pair C b ((mem_powerset.mp hS).trans he) ((mem_powerset.mp hT).trans he) hq ha hd
    _ ≤ 1 + activity l q^2 * exp 1 := by
      simp_rw [sum_add_distrib,← Finset.mul_sum]
      rw [hsum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (reference_sum ((card_le_card he).trans hb)) (sq_nonneg _))
    _ ≤ _ := by rw [add_comm]; exact add_one_le_exp _

theorem any_block (C b : Finset ι) (he : E.card ≤ l)
    (hq : 0 ≤ q) (ha : activity l q ≤ 1) :
    pairSum q C E [b] ≤ exp 1 := by
  refine le_trans ?_ (reference_sum he)
  refine sum_le_sum fun S _ => sum_le_sum fun T _ => ?_
  have hy := reference_nonneg l
  conv_lhs => rw [pairWeight,← activity_mul l q,mul_pow]
  exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (activity_nonneg l hq) ha)).trans
    (pow_le_pow_of_le_one hy (reference_le _) (by omega))

end Kpz.ThermalTransport.Difference
