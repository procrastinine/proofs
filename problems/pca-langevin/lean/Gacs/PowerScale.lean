import Gacs.Resolution
import Gacs.WalkCover

/-!
# Scales for power-law perturbations of north-east-centre voting

The incidence cap grows as `B^j` while the spatial and temporal resolution grows
as `K (B+1)^j`. The logarithm of the walk count and the total cost of expanding
one size class are both paid for by summable allowances per unit length.
-/

open Real Gacs.Toom

noncomputable section

namespace Gacs.Hybrid.Power

def cap (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => B^j

def slope (B : ℕ) : ℕ → ℝ
  | 0 => 1
  | j+1 => (j+1 : ℝ) / (B:ℝ)^j

def radius (B K j : ℕ) := K*(B+1)^j
def rate (B : ℕ) : ℝ := 8*((B:ℝ)+1)^2
def ratio (B : ℕ) : ℝ := (B:ℝ)/(B+1)
def entropy (B K : ℕ) := log (3*K:ℝ) + log (B+1:ℝ)
def coeff (B K : ℕ) (ε : ℝ) :=
  3 * entropy B K / K + 216 * (K:ℝ)^2 * B * ε
def loss (B K L : ℕ) (ε : ℝ) (j : ℕ) := (L:ℝ) * coeff B K ε * ratio B ^ j

theorem slope_pos {B : ℕ} (hB : 2 ≤ B) (j : ℕ) : 0 < slope B j := by
  cases j <;> simp only [slope] <;> positivity

theorem slope_decreasing {B : ℕ} (hB : 2 ≤ B) (j : ℕ) :
    slope B (j+1) ≤ slope B j := by
  cases j with
  | zero => simp [slope]
  | succ j =>
    have hb : (2:ℝ) ≤ B := by exact_mod_cast hB
    simp only [slope, Nat.cast_add, Nat.cast_one, pow_succ]
    rw [div_mul_eq_div_div, div_right_comm]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    nlinarith [show (0:ℝ) ≤ j from by positivity]

theorem ratio_range {B : ℕ} (hB : 2 ≤ B) :
    (1:ℝ)/2 ≤ ratio B ∧ ratio B < 1 := by
  have hb : (2:ℝ) ≤ B := by exact_mod_cast hB
  unfold ratio
  rw [le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor <;> linarith

theorem rate_pos (B : ℕ) : 0 < rate B := by unfold rate; positivity

theorem cap_le {B : ℕ} (hB : 2 ≤ B) (j : ℕ) :
    (B:ℝ)^j ≤ (cap B j + 1:ℝ)*B := by
  cases j with
  | zero =>
    simp only [cap, Nat.cast_zero, zero_add, one_mul, pow_zero]
    exact_mod_cast (by omega : 1 ≤ B)
  | succ j =>
    rw [cap, pow_succ, Nat.cast_pow]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem entropy_pos (B : ℕ) {K : ℕ} (hK : 1 ≤ K) : 0 ≤ entropy B K := by
  have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
  exact add_nonneg (log_nonneg (by linarith)) (log_nonneg (by simp))

theorem radius_pos (B : ℕ) {K : ℕ} (hK : 1 ≤ K) (j : ℕ) : 1 ≤ radius B K j := by
  unfold radius
  exact Nat.succ_le_of_lt (by positivity)

theorem count_cost {B K : ℕ} (hB : 2 ≤ B) (hK : 1 ≤ K) (L j : ℕ) (p : Pt) :
    ((walkCover L (radius B K j) p).card : ℝ) ≤
       exp (slope B (j+1) * (L * (3 * entropy B K / K) * ratio B ^ j)) := by
  let R := radius B K j
  have hr : 1 ≤ R := radius_pos B hK j
  have hr' : (0:ℝ) < R := by positivity
  have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hc : (1:ℝ) ≤ 3*R := by
    have : (1:ℝ) ≤ R := by exact_mod_cast hr
    linarith
  have ha : log (3*R:ℝ) ≤ (j+1:ℝ)*entropy B K := by
    have hx : (3*R:ℝ) = 3*K*(B+1:ℝ)^j := by
      unfold R radius
      push_cast
      ring
    rw [hx, log_mul (by positivity) (by positivity), log_pow, entropy]
    have hk' : 0 ≤ log (3*K:ℝ) := log_nonneg (by linarith)
    have hb' : 0 ≤ log (B+1:ℝ) := log_nonneg (by simp)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hk']
  have hd : ((L/R : ℕ) : ℝ) ≤ (L:ℝ)/R := Nat.cast_div_le
  calc ((walkCover L R p).card : ℝ)
    _ ≤ (((3*R:ℝ)^3)^(L/R)) := by exact_mod_cast walkCover_card L hr p
    _ = exp (((L/R : ℕ) : ℝ) * (3*log (3*R:ℝ))) := by
      rw [Real.exp_nat_mul, show (3:ℝ) = (↑(3:ℕ):ℝ) by norm_num, Real.exp_nat_mul,
        Real.exp_log (by positivity)]
    _ ≤ exp (((L:ℝ)/R) * (3*((j+1:ℝ)*entropy B K))) :=
      Real.exp_le_exp.mpr (mul_le_mul hd
        (mul_le_mul_of_nonneg_left ha (by norm_num))
        (mul_nonneg (by norm_num) (log_nonneg hc)) (by positivity))
    _ = _ := by
      congr 1
      unfold R radius ratio
      rw [slope, div_pow]
      push_cast
      field_simp

theorem insertion_cost {B K : ℕ} (hB : 2 ≤ B) (hK : 1 ≤ K)
    {ε : ℝ} (hε : 0 ≤ ε) (L j : ℕ) :
    (54 * L * (radius B K j:ℝ)^2 * ε / rate B ^ j) *
      exp (slope B (j+1) * (cap B (j+1):ℝ)) / (cap B j + 1:ℝ) ≤
      slope B (j+1) * (L * (216 * (K:ℝ)^2 * B * ε) * ratio B ^ j) := by
  have hb : (0:ℝ) < B := by positivity
  have hr := rate_pos B
  have hh := (ratio_range hB).1
  have hx : exp (slope B (j+1) * (cap B (j+1):ℝ)) ≤ 4 * (4:ℝ)^j := by
    rw [slope, cap, Nat.cast_pow, div_mul_cancel₀ _ (by positivity),
      Real.exp_add, ← mul_one (j:ℝ), Real.exp_nat_mul, mul_comm]
    have := Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286:ℝ) ≤ 4)
    exact mul_le_mul this (pow_le_pow_left₀ (exp_pos _).le this j)
      (pow_nonneg (exp_pos _).le j) (by norm_num)
  have hy : (1:ℝ) / (cap B j + 1:ℝ) ≤ B/(B:ℝ)^j := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm (B:ℝ)]
    exact cap_le hB j
  let A := 54 * L * (radius B K j:ℝ)^2 * ε / rate B ^ j
  have ha : 0 ≤ A := by unfold A; positivity
  calc
    _ ≤ A * (4*4^j) * ((B:ℝ)/(B:ℝ)^j) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hx ha) hy
        (by positivity) (by positivity)
    _ = 1/(B:ℝ)^j * (L * (216 * (K:ℝ)^2 * B * ε) * ((1:ℝ)/2)^j) := by
      unfold A radius rate
      push_cast
      rw [mul_pow ((K:ℝ)) _ 2, ← pow_mul, mul_comm j, pow_mul,
          mul_pow (8:ℝ), div_pow, show (8:ℝ) = 4*2 by norm_num, mul_pow]
      field_simp
      ring
    _ ≤ _ := by
      rw [slope]
      apply mul_le_mul (div_le_div_of_nonneg_right (by simp) (by positivity))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hh j) (by positivity))
        (by positivity) (by positivity)

end Gacs.Hybrid.Power

namespace Gacs.Hybrid.Power

variable {Ω : Type*} (r : RecordBound Pt Ω)

/-- A dyadic-type bound, with base `B`. It is enough to impose it on the
incidences inside the region currently being considered. -/
def Decay (B : ℕ) (ε : ℝ) : Prop :=
  ∀ W : Finset Pt, ∀ j, (∑ i ∈ r.bin W ∅ (cap B j), (r.degree W i:ℝ) * r.b i)
    ≤ W.card * ε / rate B ^ j

def scale {B K L : ℕ} (hB : 2 ≤ B) (hK : 1 ≤ K) (hL : 1 ≤ L)
    {ε : ℝ} (hε : 0 ≤ ε) (hd : Decay r B ε) (p : Pt) (j : ℕ) :
    r.Scale (reach L p : Set (Finset Pt)) (cap B j) (cap B (j+1))
      (slope B (j+1)) (loss B K L ε j) where
  regions := walkCover L (radius B K j) p
  cover := fun _ h => walkCover_covers (radius_pos B hK j) h
  price := 54*L*(radius B K j:ℝ)^2 * ε / rate B ^ j
  incident V hv W hw A _ := by
    have hv' := walkCover_size hL (radius_pos B hK j) p hv
    have hc : (W.card:ℝ) ≤ 54*L*(radius B K j:ℝ)^2 :=
      by exact_mod_cast (Finset.card_le_card hw).trans hv'
    have hsub : r.bin W A (cap B j) ⊆ r.bin W ∅ (cap B j) := by
      intro i hi
      obtain ⟨h, _, hh⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨h, by simp, hh⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ =>
      mul_nonneg (Nat.cast_nonneg _) (r.nonneg _))).trans ((hd W j).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc hε)
          (pow_nonneg (rate_pos B).le j)))
  budget := by
    refine (mul_le_mul (count_cost hB hK L j p)
      (Real.exp_le_exp.mpr (insertion_cost hB hK hε L j)) (exp_pos _).le (exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact le_of_eq (by unfold loss coeff; congr 1; ring)

theorem coeff_nonneg (B : ℕ) {K : ℕ} (hK : 1 ≤ K) {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ coeff B K ε := by
  have := entropy_pos B hK
  unfold coeff
  positivity

theorem sum_loss {B K : ℕ} (hB : 2 ≤ B) (hK : 1 ≤ K) (L : ℕ)
    {ε : ℝ} (hε : 0 ≤ ε) (J : ℕ) :
    ∑ j ∈ Finset.range J, loss B K L ε j ≤ L * coeff B K ε * (B+1:ℝ) := by
  have hr := ratio_range hB
  have hr₀ : 0 ≤ ratio B := by linarith [hr.1]
  simp only [loss, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _) (coeff_nonneg B hK hε))
  have h := (summable_geometric_of_lt_one hr₀ hr.2).sum_le_tsum (Finset.range J)
    (fun i _ => pow_nonneg hr₀ i)
  rw [tsum_geometric_of_lt_one hr₀ hr.2] at h
  refine h.trans_eq ?_
  unfold ratio
  have he : 1 - (B:ℝ)/(B+1) = 1/(B+1:ℝ) := by field_simp; ring
  rw [he, one_div, inv_inv]

/-- For any fixed base the walk counting cost per unit length can be made
as small as desired by increasing the initial resolution. After that there is
a positive threshold for the perturbation. -/
theorem choose_params {B : ℕ} (hB : 2 ≤ B) :
    ∃ K : ℕ, 1 ≤ K ∧ ∃ ε : ℝ, 0 < ε ∧
       16 * B * coeff B K ε * (B+1:ℝ) ≤ 1 := by
  let C := 16 * (B:ℝ) * (B+1)
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨A, ha⟩ := exists_nat_gt (max (1:ℝ) (max (B+3:ℝ) (18*C)))
  simp only [max_lt_iff] at ha
  have ha' : 1 ≤ A := by exact_mod_cast ha.1.le
  have hk : 1 ≤ A^2 := by exact Nat.one_le_pow 2 A ha'
  have ht : entropy B (A^2) ≤ 3*(A:ℝ) := by
    unfold entropy
    rw [Nat.cast_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3),
      Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)<A),
      Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)<B+1), ha.2.1]
  have h₁ : 3*entropy B (A^2)/(↑(A^2:ℕ):ℝ) ≤ 1/(2*C) := by
    rw [Nat.cast_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have h' := mul_le_mul_of_nonneg_right ht hC.le
    nlinarith [mul_le_mul_of_nonneg_right ha.2.2.le (Nat.cast_nonneg (α := ℝ) A)]
  let J := 216 * (↑(A^2:ℕ):ℝ)^2 * B
  have hJ : 0 < J := by unfold J; positivity
  let ε := (1/(2*C))/J
  have hε : 0 < ε := by unfold ε; positivity
  refine ⟨A^2, hk, ε, hε, ?_⟩
  have h' : coeff B (A^2) ε ≤ 1/C := by
    change 3*entropy B (A^2)/(↑(A^2:ℕ):ℝ) + J * ((1/(2*C))/J) ≤ _
    rw [mul_div_cancel₀ _ hJ.ne']
    exact (add_le_add_left h₁ _).trans_eq (by field_simp; ring)
  rw [mul_right_comm]
  exact (le_div_iff₀' hC).mp h'

end Gacs.Hybrid.Power
