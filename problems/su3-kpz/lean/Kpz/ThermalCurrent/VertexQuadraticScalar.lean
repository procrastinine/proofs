import Kpz.ThermalState.BlockSplit
import Kpz.ThermalState.BlockMoment

/-!
# The scalar part of the renewal equation

After subtracting the invariant expectation, the scalar part obeys
an inhomogeneous renewal equation. For each earlier length the source
has mean zero in the final block. The error in the scalar renewal law
then gives exponential decay of this component as well.
-/

noncomputable section

open Finset Filter Topology Kpz.ThermalState.Block
namespace Kpz.ThermalCurrent.Quadratic.Mixing

variable (L : Law) {r B M c : ℝ}

def row (x : ℕ → ℂ) (m : ℕ) :=
  ∑ i ∈ range m, (L.u (m-i-1):ℂ) * ((L.w i:ℂ) * x i)

private theorem shift {g : ℕ → ℂ} {x : ℕ → ℕ → ℂ}
    (hg : ∀ n, g n = ∑ i ∈ range n, (L.w i:ℂ) * (g (n-i-1) + x (n-i-1) i))
    (n : ℕ) : g n = ∑ k ∈ range n, row L (x k) (n-k) := by
  let y (j : ℕ) := ∑ i ∈ range j, (L.w i:ℂ) * x (j-i-1) i
  have hs (j : ℕ) : g j = y j + ∑ i ∈ range j, (L.w i:ℂ) * g (j-i-1) := by
    rw [hg]
    simp only [y,mul_add,sum_add_distrib,add_comm]
  rw [L.solution hs]
  simp only [y,row,Finset.mul_sum]
  rw [sum_sigma',sum_sigma' (range n)]
  refine sum_bij (fun p _ => ⟨p.1-p.2-1,p.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨j,i⟩ h
    simp only [mem_sigma,mem_range] at h ⊢
    omega
  · rintro ⟨j,i⟩ h ⟨k,l⟩ h' he
    simp only [mem_sigma,mem_range,Sigma.mk.inj_iff,heq_eq_eq] at h h' he ⊢
    omega
  · rintro ⟨k,i⟩ h
    refine ⟨⟨k+i+1,i⟩,?_,?_⟩
    · simp only [mem_sigma,mem_range] at h ⊢
      omega
    · simp; omega
  · rintro ⟨j,i⟩ h
    simp only [mem_sigma,mem_range] at h ⊢
    rw [show n-(j-i-1)-i-1 = n-j by omega]

private def recent (m i : ℕ) := if i < m then L.u (m-i-1) else 0

private lemma recent_cost (hr : 1 < r) (hr' : L.ρ*r ≤ 1) (m i : ℕ) :
    |recent L m i - L.c| * r^m ≤ (L.c+L.K) * r^(i+1) := by
  have hp := zero_lt_one.trans hr
  unfold recent
  split
  next hi =>
    refine (mul_le_mul_of_nonneg_right (L.error _) (by positivity)).trans ?_
    have h := pow_le_one₀ (mul_nonneg L.rate.le hp.le) hr' (n:=m-i-1)
    rw [mul_pow] at h
    have he : r^m = r^(m-i-1) * r^(i+1) := by rw [← pow_add]; congr 1; omega
    rw [he,← mul_assoc,mul_assoc L.K]
    exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right L.bound h).trans
      (le_add_of_nonneg_left L.cpos.le)) (by positivity)
  next hi =>
    rw [zero_sub,abs_neg,abs_of_pos L.cpos]
    exact mul_le_mul (le_add_of_nonneg_right L.bound)
      (pow_le_pow_right₀ hr.le (by omega)) (by positivity) (add_nonneg L.cpos.le L.bound)

theorem row_bound {x : ℕ → ℂ} (hr : 1 < r) (hr' : L.ρ*r ≤ 1)
    (hm : HasSum (fun i => L.w i * r^(i+1)) M)
    (hz : HasSum (fun i => (L.w i:ℂ) * x i) 0)
    (hb : ∀ i, ‖x i‖ ≤ B) (m : ℕ) :
    ‖row L x m‖ * r^m ≤ (L.c+L.K)*B*M := by
  have hp := zero_lt_one.trans hr
  have hg : HasSum (fun i => (recent L m i:ℂ) * ((L.w i:ℂ) * x i)) (row L x m) := by
    refine (show row L x m = ∑ i ∈ range m, (recent L m i:ℂ) * ((L.w i:ℂ) * x i) by
      exact sum_congr rfl fun i hi => by rw [recent,ite_eq_left (mem_range.mp hi)]) ▸ ?_
    exact hasSum_sum_of_ne_finset_zero fun i hi => by
      rw [recent,ite_eq_right (mt mem_range.mpr hi),Complex.ofReal_zero,zero_mul]
  have he := (hg.sub (hz.mul_left (L.c:ℂ))).mul_right ((r^m:ℝ):ℂ)
  rw [mul_zero,sub_zero] at he
  rw [← abs_of_pos (pow_pos hp m),← Real.norm_eq_abs,← Complex.norm_real,← norm_mul]
  refine he.norm_le_of_bounded (hm.mul_left ((L.c+L.K)*B)) (fun i => ?_)
  rw [← sub_mul,← Complex.ofReal_sub,norm_mul,norm_mul,norm_mul,Complex.norm_real,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (L.wpos _),abs_of_pos (pow_pos hp m)]
  calc
    _ = |recent L m i - L.c| * r^m * ‖x i‖ * L.w i := by ring
    _ ≤ (L.c+L.K) * r^(i+1) * B * L.w i := by
      have hc := add_nonneg L.cpos.le L.bound
      exact mul_le_mul_of_nonneg_right (mul_le_mul (recent_cost L hr hr' m i) (hb _)
        (norm_nonneg _) (by positivity)) (L.wpos _).le
    _ = _ := by ring

/-- A common weight giving decay of both scalar and renewal errors. -/
private lemma choose_weight (hc : 0 < c) :
    ∃ r M : ℝ, 1 < r ∧ L.ρ*r ≤ 1 ∧ Real.exp (-c)*r < 1 ∧ 0 ≤ M ∧
      HasSum (fun i => L.w i * r^(i+1)) M := by
  obtain ⟨s,hs,hm⟩ := L.exponential_moment
  have hr₁ : 1 < L.ρ⁻¹ := one_lt_inv₀ L.rate |>.mpr L.small
  have hr₂ : 1 < Real.exp c := Real.one_lt_exp_iff.mpr hc
  obtain ⟨r,hr,hq⟩ := exists_between (show 1 < min s (min L.ρ⁻¹ (Real.exp c)) from
    lt_min hs (lt_min hr₁ hr₂))
  have hp := zero_lt_one.trans hr
  obtain ⟨hr₃,hr₄⟩ := lt_min_iff.mp hq
  obtain ⟨hr₅,hr₆⟩ := lt_min_iff.mp hr₄
  have hb (i : ℕ) : 0 ≤ L.w i * r^(i+1) := mul_nonneg (L.wpos _).le (by positivity)
  have ht : Summable (fun i => L.w i * r^(i+1)) := by
    refine hm.of_norm_bounded fun i => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (hb _)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hr₃.le _) (L.wpos _).le
  refine ⟨r,_,hr,?_,?_,tsum_nonneg hb,ht.hasSum⟩
  · rw [← one_div,lt_div_iff₀ L.rate,mul_comm] at hr₅
    exact hr₅.le
  · rw [Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _),mul_one]
    exact hr₆

theorem scalar_decay (hc : 0 < c) :
    ∃ r K : ℝ, 1 < r ∧ Real.exp (-c)*r < 1 ∧ 0 ≤ K ∧
      ∀ {g : ℕ → ℂ} {x : ℕ → ℕ → ℂ} {B : ℝ}, 0 ≤ B →
        (∀ k, HasSum (fun i => (L.w i:ℂ) * x k i) 0) →
        (∀ k i, ‖x k i‖ ≤ B * Real.exp (-c*k)) →
        (∀ n, g n = ∑ i ∈ range n, (L.w i:ℂ) * (g (n-i-1) + x (n-i-1) i)) →
        ∀ n, ‖g n‖ * r^n ≤ K * B := by
  obtain ⟨r,M,hr,hr',hρ,hM,hm⟩ := choose_weight L hc
  have hp := zero_lt_one.trans hr
  have hρ' : 0 ≤ Real.exp (-c) * r := by positivity
  let T := ∑' k : ℕ, (Real.exp (-c)*r)^k
  have hT : 0 ≤ T := tsum_nonneg fun k => pow_nonneg hρ' k
  have hu := add_nonneg L.cpos.le L.bound
  refine ⟨r,(L.c+L.K)*M*T,hr,hρ,by positivity,?_⟩
  intro g x B hB hz hx hg n
  rw [shift L hg n]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity : 0 ≤ r^n)).trans ?_
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ k ∈ range n, ((L.c+L.K)*M*B) * (Real.exp (-c)*r)^k := by
      refine sum_le_sum fun k hk => ?_
      have hq := row_bound L hr hr' hm (hz k) (hx k) (n-k)
      have he : r^n = r^(n-k)*r^k := by rw [← pow_add,Nat.sub_add_cancel (mem_range.mp hk).le]
      rw [he,← mul_assoc]
      refine (mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ r^k)).trans_eq ?_
      rw [mul_pow,mul_comm (-c),Real.exp_nat_mul]
      ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      have hs := (summable_geometric_of_lt_one hρ' hρ).sum_le_tsum (range n)
        (fun k _ => pow_nonneg hρ' k)
      exact (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (L.c+L.K)*M*B)).trans_eq
        (by unfold T; ring)

end Kpz.ThermalCurrent.Quadratic.Mixing
