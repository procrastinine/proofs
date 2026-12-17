import Kpz.YangianBoundary.FarComparison

/-!
# A local log partition increment forgets the distant environment

Two systems and their perturbed versions agree in a common initial
segment. Truncating the relative Gibbs weights inside that segment
gives the very same operator for both systems, so only a comparison
of its expectations in the two unperturbed states is necessary.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.Lax Kpz.Setting Kpz.CurrentBound
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalState

namespace FiniteRange

variable {d n w r : ℕ} [NeZero d] {K M : ℝ}
    {A B U V : Fin n → Obs d n}

def free (A : Fin n → Obs d n) := Real.log (partition (∑ i, A i) 1).re

def quotient (A B : Fin n → Obs d n) :=
  partition (∑ i, A i) 1 / partition (∑ i, B i) 1

lemma partition_norm (hA : FiniteRange A w K) :
    ‖partition (∑ i, A i) 1‖ = (partition (∑ i, A i) 1).re := by
  have hp := partition_pos _ 1 hA.total_herm
  have e : (((partition (∑ i,A i) 1).re : ℝ) : ℂ) = partition (∑ i,A i) 1 :=
    Complex.ext rfl (partition_im _ 1 hA.total_herm).symm
  exact (congrArg (fun z : ℂ => ‖z‖) e).symm.trans (by rw [Complex.norm_real, Real.norm_eq_abs,abs_of_pos hp])

lemma free_eq (hA : FiniteRange A w K) (hB : FiniteRange B w K) :
    free A - free B = Real.log ‖quotient A B‖ := by
  rw [quotient,norm_div,partition_norm hA,partition_norm hB,
    Real.log_div (partition_pos _ 1 hA.total_herm).ne' (partition_pos _ 1 hB.total_herm).ne']
  rfl

lemma quotient_control (hA : FiniteRange A w K) (hB : FiniteRange B w K)
    (he : Agree 0 w A B) :
    0 < ‖quotient A B‖ ∧ ‖quotient A B‖⁻¹ ≤ limitCost w K := by
  refine ⟨norm_pos_iff.mpr (div_ne_zero (partition_ne_zero _ 1 hA.total_herm)
    (partition_ne_zero _ 1 hB.total_herm)),?_⟩
  rw [← norm_inv,quotient,inv_div,← ratio B A hA.positive (Nat.zero_le _)]
  exact (norm_gibbs_le _ _ _ hA.total_herm).trans
    (relative_bound hB hA he.symm (by norm_num) _)

private lemma log_upper {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : b⁻¹ ≤ M) :
    Real.log a - Real.log b ≤ M * |a-b| := by
  rw [← Real.log_div ha.ne' hb.ne']
  calc
    _ ≤ a/b-1 := Real.log_le_sub_one_of_pos (by positivity)
    _ = b⁻¹*(a-b) := by field_simp
    _ ≤ b⁻¹*|a-b| := mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right h (abs_nonneg _)

lemma log_error (hA : FiniteRange A w K) (hB : FiniteRange B w K)
    (hU : FiniteRange U w K) (hV : FiniteRange V w K)
    (he : Agree 0 w A B) (hf : Agree 0 w U V) :
    |free A - free B - (free U - free V)| ≤
      limitCost w K * ‖quotient A B - quotient U V‖ := by
  obtain ⟨ha,ha'⟩ := quotient_control hA hB he
  obtain ⟨hu,hu'⟩ := quotient_control hU hV hf
  rw [free_eq hA hB, free_eq hU hV]
  have h := (zero_le_one.trans hA.large_cost)
  apply abs_sub_le_iff.mpr
  exact ⟨(log_upper ha hu hu').trans
    (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le ..) h),
    (log_upper hu ha ha').trans (mul_le_mul_of_nonneg_left
      ((abs_norm_sub_norm_le ..).trans_eq (norm_sub_rev ..)) h)⟩

omit [NeZero d] in
lemma common (w : ℕ) (he : ∀ i : Fin n, i.val < 2*r → A i = U i)
    (hf : ∀ i : Fin n, i.val < 2*r → B i = V i) :
    restore w 0 A B 1 r = restore w 0 U V 1 r := by
  have eq {A U : Fin n → Obs d n} (ha : ∀ i : Fin n, i.val < 2*r → A i = U i) :
      window 0 A (w*count w n r) = window 0 U (w*count w n r) := by
    refine sum_congr rfl fun i hi => ha i ?_
    rw [mem_box] at hi
    unfold count at hi
    split at hi
    · omega
    · have hs := (Nat.mul_le_mul_left w (Nat.sub_le (r/w) 1)).trans (Nat.mul_div_le r w)
      omega
  rw [restore,restore,relative,relative,eq he,eq hf]

lemma quotient_error (hA : FiniteRange A w K) (hB : FiniteRange B w K)
    (he : Agree 0 w A B) (r : ℕ) :
    ‖quotient A B - gibbs (∑ i,B i) 1 (restore w 0 A B 1 r)‖ ≤
      limitCost w K * (1/2)^r := by
  rw [norm_sub_rev, quotient, ← ratio A B hA.positive (Nat.zero_le _),← gibbs_sub]
  exact (norm_gibbs_le _ _ _ hB.total_herm).trans (restore_error hA hB he (by norm_num) _)

omit [NeZero d] in
theorem increment_stable (hw : 1 ≤ w) (hk : 0 ≤ K) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ {d n : ℕ} [NeZero d] {A B U V : Fin n → Obs d n}, FiniteRange A w K →
      FiniteRange B w K → FiniteRange U w K → FiniteRange V w K →
      Agree 0 w A B → Agree 0 w U V → ∀ r : ℕ,
      (∀ i : Fin n, i.val < 2*r → A i = U i) →
      (∀ i : Fin n, i.val < 2*r → B i = V i) →
      |free A - free B - (free U - free V)| ≤ C * ρ^r := by
  obtain ⟨C,ρ,hc,hp,hr,h⟩ := environment hw hk
  let M := limitCost w K
  have hm : 0 < M := one_pos.trans_le (sufficient hw hk)
  let q := max (1/2:ℝ) ρ
  have hq : 0 < q := lt_of_lt_of_le hp (le_max_right _ _)
  refine ⟨(2+C)*M^2,q,by positivity,hq,max_lt (by norm_num) hr,?_⟩
  intro d n _ A B U V hA hB hU hV he hf r e f
  let X := restore w 0 A B 1 r
  have hx : Before r X := by
    simpa only [zero_add] using (restore_local hA hB (Nat.zero_le _) 1 r).2
  have hx' : ‖X‖ ≤ M := relative_bound hA hB he (by norm_num) _
  have ha : ‖quotient A B - gibbs (∑ i,B i) 1 X‖ ≤ M * q^r :=
    (quotient_error hA hB he r).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (le_max_left _ _) _) hm.le)
  have hu : ‖gibbs (∑ i,V i) 1 X - quotient U V‖ ≤ M * q^r := by
    rw [norm_sub_rev,show X = restore w 0 U V 1 r from common w e f]
    exact (quotient_error hU hV hf r).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (le_max_left _ _) _) hm.le)
  have hs : ‖gibbs (∑ i,B i) 1 X - gibbs (∑ i,V i) 1 X‖ ≤ C * q^r * M := by
    have hb := h hB hV (show r ≤ 2*r by omega) (Or.inl ⟨hx,f⟩)
    rw [show 2*r-r = r by omega] at hb
    exact hb.trans (mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hp.le (le_max_right _ _) _) hc.le) hx' (norm_nonneg _) (by positivity))
  have hd := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add ha ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hs hu)))
  exact (log_error hA hB hU hV he hf).trans
    ((mul_le_mul_of_nonneg_left hd hm.le).trans_eq (by ring))

end FiniteRange
end Kpz.ThermalState
