import Kpz.ModeExclusion.PulseWeighted

/-!
# A common error bound for all intensity subdivisions

At inverse window width v, use the finer width v⁻⁷² to compare two
lattice scales. The resulting additive error is smaller than v⁻⁸,
even after a relative tolerance v⁻⁹. It is therefore absorbed by
the linear time factor down to intensity ratios v⁻⁷.
-/
noncomputable section
open Real Kpz.Profile.Gauge
namespace Kpz.ModeExclusion.Quantum

variable {A H L H₀ N τ t v : ℝ} {m : ℕ}

def timeFactor (H L : ℝ) := 2*H*L + (6+4*H)*(1+L)^2 + 4*H*L + 16

def costFactor (A H L H₀ : ℝ) :=
  2*(2*timeFactor H₀ L + 48 + 4*(2049*windowRemainder A H L))

lemma factor_positive (ha : 5 ≤ A) (hh : 1 ≤ H) (hl : 1 ≤ L) (hc : 1 ≤ H₀) :
    0 < costFactor A H L H₀ := by
  have := remainder_positive ha hh hl
  unfold costFactor timeFactor
  positivity

lemma pin_rate (hv : 4 < v) (ha : 5 ≤ A) (hh : 1 ≤ H) (hl : 1 ≤ L) :
    pinningError A H L (v^72) (v^9)⁻¹ ≤ 2049*windowRemainder A H L*(v^8)⁻¹ := by
  have hv' : 1 ≤ v := by linarith
  have hp := remainder_positive ha hh hl
  have hu : (v^72)^(-(1/3:ℝ)) = (v^24)⁻¹ := by
    rw [Real.rpow_neg (by positivity),←Real.rpow_natCast_mul (by linarith)]
    norm_num
  have ha₁ : (v^24)⁻¹ ≤ (v^8)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hv' (by norm_num))
  have ha₂ : v^9 * (v^24)⁻¹ ≤ (v^8)⁻¹ := by
    rw [←div_eq_mul_inv,div_le_iff₀ (by positivity),←div_eq_inv_mul,le_div_iff₀ (by positivity),
      ←pow_add]
    exact pow_le_pow_right₀ hv' (by norm_num)
  rw [pinningError,comparisonError,hu,inv_inv]
  linarith only [mul_le_mul_of_nonneg_left ha₁ hp.le,mul_le_mul_of_nonneg_left ha₂ hp.le]

def timeScale (v N τ : ℝ) (m : ℕ) := τ*v⁻¹*log (2*N)^7*(N^2/m)

lemma scale_floor (hv : 4 < v) (hn : 1 ≤ log (2*N)) (hm : 1 ≤ m) (hm' : m ≤ N^2)
    (hτ : (v^7)⁻¹ ≤ τ) : (v^8)⁻¹ ≤ timeScale v N τ m := by
  have ht : 0 < τ := lt_of_lt_of_le (by positivity) hτ
  have hm₀ : (0:ℝ) < m := by exact_mod_cast hm
  rw [show (v^8)⁻¹ = (v^7)⁻¹*v⁻¹ by rw [pow_succ,mul_inv],timeScale]
  exact (mul_le_mul_of_nonneg_right hτ (by positivity)).trans
    ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ hn (n:=7))).trans
      (le_mul_of_one_le_right (by positivity) ((one_le_div hm₀).mpr hm')))

lemma direct_rate (hv : 4 < v) (hc : 1 ≤ H₀) (ht : |t| ≤ L) (hn : v ≤ N)
    (hl : 1 ≤ log (2*N)) (hm : 1 ≤ m) (hm' : m ≤ N^2)
    (hτ : (v^7)⁻¹ ≤ τ) (hτ' : τ ≤ 1) :
    directCost H₀ N v⁻¹ (τ*t) (v^9) m ≤ timeFactor H₀ L * timeScale v N τ m := by
  have hs := scale_floor hv hl hm hm' hτ
  have hn' : 1 ≤ N := by linarith
  have hu : 0 ≤ τ := (show 0 ≤ (v^7)⁻¹ by positivity).trans hτ
  have ht' : |τ*t| ≤ L := by
    rw [abs_mul,abs_of_nonneg hu]
    exact (mul_le_of_le_one_left (abs_nonneg _) hτ').trans ht
  have hU : 0 ≤ L := (abs_nonneg _).trans ht
  have hz : 0 ≤ timeScale v N τ m := (show 0 ≤ (v^8)⁻¹ by positivity).trans hs
  have h₁ : (N^8)⁻¹ ≤ timeScale v N τ m :=
    (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hn 8)).trans hs
  have h₂ : (N^110)⁻¹ ≤ timeScale v N τ m :=
    (inv_anti₀ (by positivity) (pow_le_pow_right₀ hn' (show 8 ≤ 110 by norm_num))).trans h₁
  have h₃ : (v^9)⁻¹ ≤ timeScale v N τ m :=
    (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith : 1 ≤ v) (by norm_num))).trans hs
  rw [directCost,timeFactor,add_mul,add_mul,add_mul]
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · rw [abs_mul,abs_of_nonneg hu,show 2*H₀*(τ*|t|)*N^2*v⁻¹*log (2*N)^7*(m:ℝ)⁻¹ =
      2*H₀*|t| *timeScale v N τ m by unfold timeScale;ring]
    gcongr
  · rw [vectorConstant,abs_zero,add_zero,div_eq_mul_inv]
    gcongr
  · rw [div_eq_mul_inv]
    gcongr
  · rw [div_eq_mul_inv]
    gcongr

lemma accuracy (hv : 4 < v) : 0 < (v^9)⁻¹ ∧ (v^9)⁻¹ ≤ 1/2 := by
  refine ⟨by positivity,?_⟩
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  linarith [le_self_pow₀ (by linarith : 1 ≤ v) (by decide : (9:ℕ) ≠ 0)]

lemma budget_rate (hv : 4 < v) (ha : 5 ≤ A) (hh : 1 ≤ H)
    (hc : 1 ≤ H₀) (ht : |t| ≤ L) (hL : 1 ≤ L)
    (hn : v ≤ N) (hl : 1 ≤ log (2*N)) (hm : 1 ≤ m) (hm' : m ≤ N^2)
    (hτ : (v^7)⁻¹ ≤ τ) (hτ' : τ ≤ 1) :
    weightedBudget A H L (v^72) (v^9)⁻¹ H₀ N v⁻¹ (τ*t) (v^9) m ≤
      costFactor A H L H₀ * timeScale v N τ m := by
  let θ := timeScale v N τ m
  let R := windowRemainder A H L
  let D := timeFactor H₀ L
  have hr : 0 < R := remainder_positive ha hh hL
  have hd : 0 < D := by unfold D timeFactor;positivity
  have hs : (v^8)⁻¹ ≤ θ := scale_floor hv hl hm hm' hτ
  have he : (v^9)⁻¹ ≤ θ :=
    (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith : 1 ≤ v) (by norm_num))).trans hs
  have hz : 0 < θ := (show 0 < (v^8)⁻¹ by positivity).trans_le hs
  obtain ⟨ha₁,ha₂⟩ := accuracy hv
  have hu : (1+(v^9)⁻¹)*directCost H₀ N v⁻¹ (τ*t) (v^9) m ≤ 2*(D*θ) := by
    refine (mul_le_mul_of_nonneg_left (direct_rate hv hc ht hn hl hm hm' hτ hτ') (by positivity)).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hp : pinningError A H L (v^72) (v^9)⁻¹ ≤ 2049*R*θ :=
    (pin_rate hv ha hh hL).trans (mul_le_mul_of_nonneg_left hs (by positivity))
  rw [weightedBudget,div_le_iff₀ (by linarith)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (show (1:ℝ)/2 ≤ 1-(v^9)⁻¹ by linarith) (mul_nonneg (factor_positive ha hh hL hc).le hz.le))
  change _ ≤ 2*(2*D+48+4*(2049*R))*θ*(1/2)
  linarith only [hu,hp,he]

lemma margin_admissible (hv : 4 < v) (ha : 5 ≤ A) (hn : (v^72)^A ≤ N) :
    v ≤ N ∧ 1 ≤ v^9 ∧ v^9 ≤ N^(1/10:ℝ) := by
  have hv' : 1 ≤ v := by linarith
  have h : v^90 ≤ N := by
    refine le_trans ?_ hn
    rw [←Real.rpow_natCast v 90,←Real.rpow_natCast_mul (by positivity)]
    apply Real.rpow_le_rpow_of_exponent_le hv'
    norm_num
    linarith
  refine ⟨(le_self_pow₀ hv' (by decide : (90:ℕ) ≠ 0)).trans h,one_le_pow₀ hv',?_⟩
  refine le_trans ?_ (Real.rpow_le_rpow (by positivity) h (by norm_num : (0:ℝ) ≤ 1/10))
  rw [←Real.rpow_natCast_mul (by positivity)]
  norm_num

end Kpz.ModeExclusion.Quantum
