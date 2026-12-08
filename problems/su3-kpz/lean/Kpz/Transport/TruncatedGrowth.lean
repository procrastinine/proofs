import Kpz.Transport.TruncatedMoment
import Kpz.Transport.BondTail

/-! Spatial weights of the truncated second moment and its macroscopic growth. -/
noncomputable section
open Real Set Filter Finset Matrix
open scoped Topology
namespace Kpz.Transport

open Kpz.Setting
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

def truncatedWeight (M : ℕ) (x : ℤ) := ∑ m ∈ Finset.Icc (-(M:ℤ)) M, cutWeight x m

lemma truncatedWeight_inner (M : ℕ) {x : ℤ} (hx : |x| ≤ (M:ℤ)+1) :
    truncatedWeight M x = (x:ℝ)^2 := by
  rw [← tsum_cutWeight, truncatedWeight, tsum_eq_sum (s := Finset.Icc (-(M:ℤ)) M)]
  intro m hm
  have hm' : |x| ≤ |m| := by simp only [Finset.mem_Icc] at hm; rw [le_abs]; omega
  apply max_eq_right
  exact sub_nonpos.mpr (by exact_mod_cast hm')

lemma truncatedWeight_outer (M : ℕ) {x : ℤ} (hx : (M:ℤ) ≤ |x|) :
    truncatedWeight M x = (2*M+1)*|(x:ℝ)|-M*(M+1) := by
  have hx' : (M:ℝ) ≤ |(x:ℝ)| := by exact_mod_cast hx
  unfold truncatedWeight
  rw [sum_Icc_even _ (fun m => by simp [cutWeight]) M]
  have h (i : ℕ) (hi : i ∈ range M) : cutWeight x ((i:ℤ)+1) = |(x:ℝ)|-((i:ℝ)+1) := by
    have e : (i:ℝ)+1 ≤ M := by exact_mod_cast (mem_range.mp hi : i+1 ≤ M)
    simp [cutWeight, abs_of_nonneg (by positivity : (0:ℝ) ≤ i+1), max_eq_left (sub_nonneg.mpr (e.trans hx'))]
  rw [Finset.sum_congr rfl h,sum_sub_distrib]
  have H : ∀ N : ℕ, (∑ i ∈ range N, ((i:ℝ)+1)) = N*(N+1)/2 := by
    intro N; induction N with
    | zero => simp
    | succ N ih => rw [sum_range_succ,ih]; push_cast; ring
  rw [H]
  simp [cutWeight]; ring

private lemma weighted_abs_sum (ht : trace q = 0) (t : ℝ) :
    Summable fun x : ℤ => (x:ℝ)^2 * |ct q t x| :=
  Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun x => mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)) ((swapBond d).ct_summable ht t)

theorem truncated_remainder (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (t : ℝ) (M : ℕ) :
    (∑' x : ℤ, (x:ℝ)^2 * ct q t x) = truncatedMoment q t M +
      ∑' x : ℤ, if (M:ℤ)+2 ≤ |x| then (|(x:ℝ)|-M)*(|(x:ℝ)|-M-1)*ct q t x else 0 := by
  have hw (x : ℤ) : 0 ≤ truncatedWeight M x ∧ truncatedWeight M x ≤ (x:ℝ)^2 := by
    refine ⟨sum_nonneg fun _ _ => le_max_right _ _, ?_⟩
    by_cases h : |x| ≤ (M:ℤ)+1
    · rw [truncatedWeight_inner M h]
    · rw [truncatedWeight_outer M (by omega), ← sq_abs]
      have hh : (M:ℝ)+1 ≤ |(x:ℝ)| := by exact_mod_cast (le_of_not_ge h)
      nlinarith [mul_nonneg (show 0 ≤ |(x:ℝ)|-M by linarith) (by linarith : 0 ≤ |(x:ℝ)|-M-1)]
  have hS := weighted_abs_sum ht t
  have h1 : Summable (fun x : ℤ => (x:ℝ)^2*ct q t x) := Summable.of_norm_bounded hS
    (fun x => by simp [Real.norm_eq_abs])
  have h2 : Summable (fun x : ℤ => truncatedWeight M x*ct q t x) := Summable.of_norm_bounded hS
    (fun x => by rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hw x).1]; exact mul_le_mul_of_nonneg_right (hw x).2 (abs_nonneg _))
  rw [truncated_weight_formula hH h0 ht]
  change _ = (∑' x : ℤ, truncatedWeight M x*ct q t x) + _
  apply (sub_eq_iff_eq_add').mp
  rw [← h1.tsum_sub h2]
  apply tsum_congr
  intro x
  split_ifs with h
  · rw [truncatedWeight_outer M (by omega), ← sq_abs (x:ℝ)]; ring
  · rw [truncatedWeight_inner M (by omega)]; ring

/-- The omitted transfer covariances account for the complete residual. -/
theorem cut_tail_decomposition (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (t : ℝ) (M : ℕ) :
    (∑' x : ℤ, (x:ℝ)^2*ct q t x) = truncatedMoment q t M +
      ∑' m : ↑((Finset.Icc (-(M:ℤ)) M : Finset ℤ) : Set ℤ)ᶜ, cutCov q t m := by
  have H := sum_cut_covariances hH h0 ht t
  exact H.tsum_eq ▸ (H.summable.sum_add_tsum_compl (s:=Finset.Icc (-(M:ℤ)) M)).symm

/-- Only the negative part of the omitted transfer covariances can lower the full moment. -/
theorem cut_negative_tail (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (t : ℝ) :
    let X := ∑' x : ℤ, |(x:ℝ)| * ct q t x
    let M := ⌊X/2⌋₊
    X^2/4 - (∑' m : ↑((Finset.Icc (-(M:ℤ)) M : Finset ℤ) : Set ℤ)ᶜ, max (-cutCov q t m) 0)
      ≤ ∑' x : ℤ, (x:ℝ)^2*ct q t x := by
  let X := ∑' x : ℤ, |(x:ℝ)| * ct q t x
  let M := ⌊X/2⌋₊
  let S : Set ℤ := ((Finset.Icc (-(M:ℤ)) M : Finset ℤ) : Set ℤ)ᶜ
  have hsum := (sum_cut_covariances hH h0 ht t).summable.subtype (fun x => x ∈ S)
  have hn : Summable (fun m : S => max (-cutCov q t m) 0) :=
    Summable.of_nonneg_of_le (fun _ => le_max_right _ _) (fun m => max_le (neg_le_abs _) (abs_nonneg _)) hsum.abs
  have hneg : (∑' m : S, -cutCov q t m) ≤ ∑' m : S, max (-cutCov q t m) 0 :=
    hsum.neg.tsum_le_tsum (fun m : S => le_max_left (-cutCov q t m) 0) hn
  rw [tsum_neg] at hneg
  have hb := (truncated_at_half hH h0 ht t).1
  change X^2/4 ≤ truncatedMoment q t M at hb
  change X^2/4 - (∑' m : S, max (-cutCov q t m) 0) ≤ _
  rw [cut_tail_decomposition hH h0 ht t M]
  change X^2/4 - (∑' m : S, max (-cutCov q t m) 0) ≤ truncatedMoment q t M+(∑' m : S, cutCov q t m)
  linarith

end Kpz.Transport

namespace Kpz.Main

open Kpz.Setting
open Kpz.Transport
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

/-- Two-sided subpolynomial bounds at the half-variance cutoff, uniform in the charge. -/
theorem truncated_second_moment_bounds (hd : 2 ≤ d) :
    ∃ a b B : ℝ, 0 < a ∧ 0 < b ∧ 0 ≤ B ∧ ∀ᶠ t : ℝ in atTop,
      ∀ q : Matrix (Fin d) (Fin d) ℂ, qᴴ = q → q ≠ 0 → trace q = 0 →
        a*t^((4:ℝ)/3)*exp (-B*Phi (log t)) ≤ truncatedMoment q t ⌊bondVariance q t/2⌋₊ ∧
        truncatedMoment q t ⌊bondVariance q t/2⌋₊ ≤ b*t^((4:ℝ)/3)*exp (B*Phi (log t)) := by
  obtain ⟨l,U,B,T,hl,hU,hB,hT,H⟩ := bond_growth_log d hd
  have hlarge := ((tendsto_exp_growth (by norm_num : 0 < (2/3:ℝ)) B).const_mul_atTop hl).eventually_ge_atTop 1
  refine ⟨l^2/4,2*U^2,2*B,by positivity,by positivity,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ), tendsto_log_atTop.eventually_ge_atTop T, tendsto_log_atTop.eventually hlarge] with t htp htT hL q hH h0 ht
  have hb := H q hH h0 ht (log t) htT
  rw [exp_log htp] at hb
  have hh := truncated_at_half hH h0 ht t
  change (bondVariance q t)^2/4 ≤ truncatedMoment q t ⌊bondVariance q t/2⌋₊ ∧ truncatedMoment q t ⌊bondVariance q t/2⌋₊ ≤ (bondVariance q t)^2 + bondVariance q t at hh
  have hX : 1 ≤ bondVariance q t := hL.trans hb.1
  have he (A : ℝ) : (exp (2/3*log t + A*Phi (log t)))^2 = t^((4:ℝ)/3)*exp (2*A*Phi (log t)) := by
    rw [← Real.exp_nat_mul,Real.rpow_def_of_pos htp,← exp_add]; congr 1; ring
  constructor
  · have h := pow_le_pow_left₀ (mul_pos hl (exp_pos _)).le hb.1 2
    rw [mul_pow, sub_eq_add_neg, show -(B*Phi (log t)) = -B*Phi (log t) by ring, he] at h
    rw [show 2 * -B = -(2*B) by ring] at h
    nlinarith only [h,hh.1]
  · have h := pow_le_pow_left₀ (zero_le_one.trans hX) hb.2 2
    rw [mul_pow,he] at h
    nlinarith only [h,hh.2,le_self_pow₀ hX (by decide : 2 ≠ 0)]
 
/-- The moment truncated at half of X₁ grows on the same logarithmic scale as X₂. -/
theorem truncated_second_moment_log_limit (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) :
    Tendsto (fun t : ℝ => log (truncatedMoment q t ⌊bondVariance q t/2⌋₊) / log t) atTop (𝓝 ((4:ℝ)/3)) := by
  obtain ⟨a,b,B,ha,-,-,H⟩ := truncated_second_moment_bounds hd
  exact log_power_limit ha (H.mono fun _ h => h q hH h0 ht)

end Kpz.Main
