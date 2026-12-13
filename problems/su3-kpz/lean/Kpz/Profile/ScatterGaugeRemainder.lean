import Kpz.Profile.ScatterGaugeSuperposition

/-!
# Errors at a pair of neighbouring cutoffs

Write u and v for the reciprocal cutoffs, with u ≤ v ≤ 2u. The
direct spectral bound is useful up to a fixed power of u. Beyond that
power the polynomial error of the two-list comparison is smaller.
-/
noncomputable section
open Real Set Filter Topology
namespace Kpz.Profile.Gauge

variable {u v N A H L x t δ : ℝ}

def rawFactor (A H L : ℝ) :=
  21*(6+4*H)*L^2 * (1+((1+2*A)*112)^7)

def pairSize (H u v x t : ℝ) :=
  H*((1+|x|+|t|)*u)^6 + H*((1+|x|+|t|)*v)^6

def pairFactor (H L : ℝ) := H*(momentConstant 18+3)*(1+2*H*(2*L)^6)^18

def windowRemainder (A H L : ℝ) := rawFactor A H L + pairFactor H L

lemma moment18_nonneg : 0 ≤ momentConstant 18 := by unfold momentConstant; positivity

lemma rawFactor_positive (ha : 5 ≤ A) (hh : 1 ≤ H) (hL : 1 ≤ L) :
    0 < rawFactor A H L := by
  have : 0 < A := by linarith
  unfold rawFactor
  positivity

lemma pairFactor_positive (hh : 1 ≤ H) (L : ℝ) : 0 < pairFactor H L := by
  have := moment18_nonneg
  unfold pairFactor
  positivity

lemma remainder_positive (ha : 5 ≤ A) (hh : 1 ≤ H) (hL : 1 ≤ L) :
    0 < windowRemainder A H L := add_pos (rawFactor_positive ha hh hL) (pairFactor_positive hh L)

lemma log_window (hu : 4 < u) (ha : 5 ≤ A) (hn : 1 ≤ N)
    (hn' : N ≤ (2*u)^A) : log (2*N)^7 ≤ ((1+2*A)*112)^7 * u^(1/16:ℝ) := by
  have h : 0 < u := by linarith
  have hc : 0 < A := by linarith
  have h₁ : log 2 ≤ log u := log_le_log (by norm_num) (by linarith)
  have h₂ : log N ≤ A*(log 2+log u) := by
    have hN := log_le_log (zero_lt_one.trans_le hn) hn'
    rwa [log_rpow (by positivity),log_mul (by norm_num) h.ne'] at hN
  have h₃ : log (2*N) ≤ (1+2*A)*log u := by
    rw [log_mul (by norm_num) (by linarith)]
    nlinarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₁ hc.le]
  have h₄ : log (2*N) ≤ (1+2*A)*112*u^(1/112:ℝ) :=
    h₃.trans ((mul_le_mul_of_nonneg_left (log_le_rpow_div h.le (by norm_num : (0:ℝ) < 1/112))
      (by positivity : 0 ≤ 1+2*A)).trans_eq (by ring))
  refine (pow_le_pow_left₀ (log_nonneg (by linarith)) h₄ 7).trans_eq ?_
  rw [mul_pow,←Real.rpow_mul_natCast h.le]
  norm_num

lemma raw_rates (hu : 4 < u) (hv : u ≤ v) (ha : 5 ≤ A)
    (hn : 1 ≤ N) (hn' : N ≤ (2*u)^A) :
    (u^(1/2:ℝ))⁻¹ + u^(1/2:ℝ)*v⁻¹*log (2*N)^7 ≤
      (1+((1+2*A)*112)^7)*u^(-(7/16:ℝ)) := by
  have h : 0 < u := by linarith
  have hc : 0 < A := by linarith
  have h₁ : (u^(1/2:ℝ))⁻¹ ≤ u^(-(7/16:ℝ)) := by
    rw [← Real.rpow_neg h.le]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [add_mul,one_mul]
  refine add_le_add h₁ ?_
  calc
    _ ≤ u^(1/2:ℝ)*u⁻¹*(((1+2*A)*112)^7*u^(1/16:ℝ)) := by
      have hl := log_nonneg (show 1 ≤ 2*N by linarith)
      gcongr
      exact log_window hu ha hn hn'
    _ = ((1+2*A)*112)^7*(u^(1/2:ℝ)*u⁻¹*u^(1/16:ℝ)) := by ring
    _ = _ := by
      rw [←Real.rpow_neg_one u,←Real.rpow_add h,←Real.rpow_add h]
      norm_num

lemma raw_budget (hu : 4 < u) (hv : u ≤ v) (ha : 5 ≤ A) (hh : 1 ≤ H) (hL : 1 ≤ L)
    (hn : 1 ≤ N) (hn' : N ≤ (2*u)^A) (hx : 1+|x|+|t| ≤ L*u^(1/32:ℝ)) :
    vectorBudget H N v⁻¹ x t (u^(1/2:ℝ)) ≤ windowRemainder A H L * u^(-(1/3:ℝ)) := by
  have h : 0 < u := by linarith
  have hc : 0 < A := by linarith
  have h₁ := raw_rates hu hv ha hn hn'
  have h₂ := zero_lt_one.trans_le hh
  have h₃ : 0 < v := h.trans_le hv
  have h₄ := log_nonneg (show 1 ≤ 2*N by linarith)
  unfold vectorBudget vectorConstant
  calc
    _ ≤ 21*((6+4*H)*(L*u^(1/32:ℝ))^2)*((1+((1+2*A)*112)^7)*u^(-(7/16:ℝ))) := by
      gcongr
    _ = rawFactor A H L * ((u^(1/32:ℝ))^2*u^(-(7/16:ℝ))) := by unfold rawFactor; ring
    _ ≤ _ := by
      rw [←Real.rpow_mul_natCast h.le,←Real.rpow_add h]
      exact mul_le_mul (le_add_of_nonneg_right (pairFactor_positive hh L).le)
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) (by positivity)
        (remainder_positive ha hh hL).le

lemma pairSize_one (hh : 1 ≤ H) (hu : 4 < u) (v x t : ℝ) : 1 ≤ pairSize H u v x t := by
  have hu' : 1 ≤ u := by linarith
  have ht : 1 ≤ 1+|x|+|t| := by linarith [abs_nonneg x,abs_nonneg t]
  exact (one_le_mul_of_one_le_of_one_le hh
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le ht hu'))).trans
      (le_add_of_nonneg_right (by positivity))

lemma pairSize_bound (hu : 4 < u) (hv : u ≤ v) (hv' : v ≤ 2*u)
    (hh : 1 ≤ H) (hL : 1 ≤ L) (hx : 1+|x|+|t| ≤ L*u^(1/32:ℝ)) :
    (1+pairSize H u v x t)^18 ≤ (1+2*H*(2*L)^6)^18 * u^216 := by
  have h : 0 < u := by linarith
  have h' : 1 ≤ u := by linarith
  have hx' : 1+|x|+|t| ≤ L*u := by
    apply hx.trans
    exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le h'
      (by norm_num : (1/32:ℝ) ≤ 1)).trans_eq (Real.rpow_one u)) (by linarith)
  have hm (w : ℝ) (hw : u ≤ w) (hw' : w ≤ 2*u) :
      H*((1+|x|+|t|)*w)^6 ≤ H*(2*L)^6*u^12 := by
    have : 0 < w := h.trans_le hw
    calc _ ≤ H*((L*u)*(2*u))^6 := by gcongr
      _ = _ := by ring
  have hd : 1+pairSize H u v x t ≤ (1+2*H*(2*L)^6)*u^12 := by
    unfold pairSize
    linarith only [hm u le_rfl (by linarith),hm v hv hv',one_le_pow₀ h' (n := 12)]
  have hz := pairSize_one hh hu v x t
  refine (pow_le_pow_left₀ (by linarith) hd 18).trans_eq ?_
  rw [mul_pow,←pow_mul]

set_option maxRecDepth 4096 in
lemma pair_budget (hu : 4 < u) (hv : u ≤ v) (hv' : v ≤ 2*u)
    (ha : 5 ≤ A) (hd : 0 < δ) (ha' : 217 ≤ A*(δ/2)) (hh : 1 ≤ H) (hL : 1 ≤ L)
    (hn : u^A ≤ N) (hx : 1+|x|+|t| ≤ L*u^(1/32:ℝ)) :
    listBudget (pairSize H u v x t) H N δ ≤ windowRemainder A H L * u^(-(1/3:ℝ)) := by
  have h : 0 < u := by linarith
  have h' : 0 < N := (Real.rpow_pos_of_pos h _).trans_le hn
  have hm := moment18_nonneg
  have hr : u^217 ≤ N^(δ/2) := by
    refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hn (by positivity : 0 ≤ δ/2))
    rw [←Real.rpow_mul h.le,← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num;exact ha')
  have hw := pairSize_bound hu hv hv' hh hL hx
  unfold listBudget
  calc
    _ ≤ H / u^217 * (momentConstant 18+3)*((1+2*H*(2*L)^6)^18*u^216) := by
      have hp := zero_lt_one.trans_le hh
      exact mul_le_mul (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left hp.le (by positivity) hr) (by positivity)) hw
        (by positivity) (by positivity)
    _ = pairFactor H L * u⁻¹ := by
      unfold pairFactor
      rw [show u^217 = u^216*u from pow_succ _ _]
      field_simp
    _ ≤ _ := by
      rw [←Real.rpow_neg_one u]
      exact mul_le_mul (le_add_of_nonneg_left (rawFactor_positive ha hh hL).le)
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) (by positivity)
        (remainder_positive ha hh hL).le

end Kpz.Profile.Gauge
