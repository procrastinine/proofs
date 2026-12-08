import Kpz.Singlet.Volume
import Kpz.Singlet.Gauge

/-! Proof of thm:singlet-bond: `Kpz.Singlet.SingletBondDiffusive`.

The finite-volume bounds `Kpz.Singlet.tlVar_le` and `Kpz.Singlet.tlVar_ge` are used on the chain
of `2 n₀` sites with `n₀ = ⌈A (1 + |t|)⌉`. The comparison of consecutive chains
(`Kpz.Singlet.sqrt_tlVar_step`) transfers them to all longer chains and to the limit `n → ∞`, and
the gauge transformation of lem:alternating (`Kpz.Singlet.transferVariance_eq`) transfers them
from the Temperley--Lieb picture to the chain of def:singlet. -/

noncomputable section
open Matrix Finset Filter
open scoped Topology

namespace Kpz.Singlet

open Branch (chi chi_nonneg)

variable {d : ℕ}

theorem tlVar_nonneg (q : Fin d → ℝ) (n : ℕ) (t : ℝ) : 0 ≤ tlVar q n t :=
  div_nonneg (hs_nonneg _) (by positivity)

/-! ### The limit of infinite volume -/

/-- The rate of the comparison of consecutive chains. -/
def rate (d : ℕ) (q : Fin d → ℝ) (t : ℝ) : ℝ :=
  2 * d * √(chi q) * Real.exp (40 * d * |t|) * |t|

/-- The square root of the variance converges as `n → ∞`, with an explicit rate. -/
theorem exists_sqrt_limit (q : Fin d → ℝ) (t : ℝ) :
    ∃ a : ℝ, Tendsto (fun n => √(tlVar q n t)) atTop (𝓝 a) ∧
      ∀ m, |√(tlVar q (m + 2) t) - a| ≤ rate d q t / 3 * (1 / 4) ^ m := by
  set f : ℕ → ℝ := fun m => √(tlVar q (m + 2) t) with hf
  have hu : ∀ m, dist (f m) (f (m + 1)) ≤ rate d q t / 4 * (1 / 4) ^ m := by
    intro m
    rw [Real.dist_eq, abs_sub_comm]
    refine (sqrt_tlVar_step q m t).trans (le_of_eq ?_)
    unfold rate
    rw [pow_succ, one_div, inv_pow]
    field_simp
  have hc := cauchySeq_of_le_geometric (1 / 4) (rate d q t / 4) (by norm_num) hu
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨a, (tendsto_add_atTop_iff_nat 2).1 ha, fun m => ?_⟩
  have := dist_le_of_le_geometric_of_tendsto (1 / 4) (rate d q t / 4) (by norm_num) hu ha m
  rw [Real.dist_eq] at this
  refine this.trans (le_of_eq ?_)
  ring

/-! ### Elementary estimates -/

theorem four_pow_ge (hd : 1 ≤ d) {t : ℝ} {n₀ m₀ : ℕ} (hn : n₀ = m₀ + 3)
    (hA : 200 * (d : ℝ) ^ 2 * (1 + |t|) ≤ n₀) :
    6 * (d : ℝ) ^ 2 * n₀ * Real.exp (40 * d * |t|) ≤ 4 ^ (m₀ + 1) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have ht := abs_nonneg t
  have hn' : (n₀ : ℝ) = m₀ + 3 := by rw [hn]; push_cast; ring
  set x : ℝ := ((m₀ : ℝ) + 1) / 2 with hx
  have h4 : Real.exp ((m₀ : ℝ) + 1) ≤ 4 ^ (m₀ + 1) := by
    have he : Real.exp 1 ≤ 4 := by have := Real.exp_one_lt_d9; linarith
    have := pow_le_pow_left₀ (Real.exp_pos 1).le he (m₀ + 1)
    rw [← Real.exp_nat_mul, mul_one] at this
    push_cast at this
    exact this
  have h1 : (n₀ : ℝ) / 2 ≤ Real.exp x := by
    have := Real.add_one_le_exp x
    rw [hx] at this ⊢
    linarith
  have hdd : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  have hdt : (d : ℝ) * |t| ≤ (d : ℝ) ^ 2 * |t| := mul_le_mul_of_nonneg_right hdd ht
  have hx2 : 12 * (d : ℝ) ^ 2 + 40 * d * |t| ≤ x := by
    rw [hx]; nlinarith
  have h2 : 12 * (d : ℝ) ^ 2 * Real.exp (40 * d * |t|) ≤ Real.exp x := by
    calc 12 * (d : ℝ) ^ 2 * Real.exp (40 * d * |t|)
        ≤ Real.exp (12 * (d : ℝ) ^ 2) * Real.exp (40 * d * |t|) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (12 * (d : ℝ) ^ 2)])
            (Real.exp_pos _).le
      _ = Real.exp (12 * (d : ℝ) ^ 2 + 40 * d * |t|) := (Real.exp_add _ _).symm
      _ ≤ Real.exp x := Real.exp_le_exp.2 hx2
  calc 6 * (d : ℝ) ^ 2 * n₀ * Real.exp (40 * d * |t|)
      = (n₀ : ℝ) / 2 * (12 * (d : ℝ) ^ 2 * Real.exp (40 * d * |t|)) := by ring
    _ ≤ Real.exp x * Real.exp x := mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le
    _ = Real.exp ((m₀ : ℝ) + 1) := by rw [← Real.exp_add]; congr 1; rw [hx]; ring
    _ ≤ 4 ^ (m₀ + 1) := h4

theorem sq_le_of_close {x y e : ℝ} (h : |x - y| ≤ e) : x ^ 2 ≤ 2 * y ^ 2 + 2 * e ^ 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  nlinarith [sq_nonneg (x - 2 * y), mul_nonneg (sub_nonneg.2 h2) (by linarith : 0 ≤ e + (x - y))]

theorem sq_ge_of_close {x y e : ℝ} (h : |x - y| ≤ e) (hy : 2 * e ≤ y) (he : 0 ≤ e) :
    y ^ 2 / 4 ≤ x ^ 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  nlinarith

/-! ### All chains longer than `2 n₀` -/

/-- For `n ≥ 200 d² (1 + |t|)` the square root of the variance is within `√χ/2` of its limit. -/
theorem sqrt_tlVar_close (hd : 1 ≤ d) (q : Fin d → ℝ) (t : ℝ) {a : ℝ}
    (ha : ∀ m, |√(tlVar q (m + 2) t) - a| ≤ rate d q t / 3 * (1 / 4) ^ m)
    {n : ℕ} (hA : 200 * (d : ℝ) ^ 2 * (1 + |t|) ≤ n) :
    |√(tlVar q n t) - a| ≤ √(chi q) / 2 := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have ht := abs_nonneg t
  have h3 : (3 : ℝ) ≤ n := by
    have h1 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    have := mul_le_mul h1 (by linarith : (1 : ℝ) ≤ 1 + |t|) zero_le_one (by positivity)
    linarith
  have h3' : 3 ≤ n := by exact_mod_cast h3
  obtain ⟨m₀, hn⟩ : ∃ m₀, n = m₀ + 3 := ⟨n - 3, by omega⟩
  have hkey := four_pow_ge hd hn hA
  have h := ha (m₀ + 1)
  rw [show m₀ + 1 + 2 = n by omega] at h
  refine h.trans ?_
  have hχ := Real.sqrt_nonneg (chi q)
  have hE := Real.exp_pos (40 * (d : ℝ) * |t|)
  have h4 : (0 : ℝ) < 4 ^ (m₀ + 1) := by positivity
  have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  have htn : |t| ≤ n := by
    have := mul_le_mul_of_nonneg_right hd2 (by linarith : (0 : ℝ) ≤ 1 + |t|)
    linarith
  have hsmall : 4 * (d : ℝ) * |t| * Real.exp (40 * d * |t|) ≤ 3 * 4 ^ (m₀ + 1) := by
    have hdd : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : (d : ℝ) * |t| ≤ d * n := mul_le_mul_of_nonneg_left htn (by linarith)
    have h2 : (d : ℝ) * n ≤ (d : ℝ) ^ 2 * n := mul_le_mul_of_nonneg_right hdd hn0
    have : 4 * (d : ℝ) * |t| ≤ 6 * (d : ℝ) ^ 2 * n := by nlinarith
    have := mul_le_mul_of_nonneg_right this hE.le
    linarith
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ h4]
  unfold rate
  nlinarith [mul_le_mul_of_nonneg_left hsmall hχ]

/-! ### The constants -/

/-- `n₀ ≤ N |t|` for `|t| ≥ 1`. -/
def cN (d : ℕ) : ℝ := 2 * (200 * (d : ℝ) ^ 2 + 1)

def c2 (d : ℕ) : ℝ := vel d ^ 2 / (6 * (d : ℝ) ^ 5 * cN d)

def cK (d : ℕ) : ℝ := 1792 * cN d ^ 2

def cmu (d : ℕ) : ℝ := 1 + 2 * cK d / c2 d

def c3 (d : ℕ) : ℝ := c2 d / (4 * cmu d)

def ct0 (d : ℕ) : ℝ := max 1 ((18 / c3 d) ^ 2)

theorem vel_ge_third (hd : 3 ≤ d) : 1 / 3 ≤ vel d := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  unfold vel
  have : 2 / (d : ℝ) ≤ 2 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd3
  linarith

theorem cN_pos (d : ℕ) : 0 < cN d := by unfold cN; positivity

theorem c2_pos (hd : 3 ≤ d) : 0 < c2 d := by
  have := vel_ge_third hd
  have hd0 : (0 : ℝ) < d := by positivity
  unfold c2
  have := cN_pos d
  positivity

theorem cK_pos (d : ℕ) : 0 < cK d := by have := cN_pos d; unfold cK; positivity

theorem cmu_ge_one (hd : 3 ≤ d) : 1 ≤ cmu d := by
  have := c2_pos hd
  have := cK_pos d
  unfold cmu
  have : 0 ≤ 2 * cK d / c2 d := by positivity
  linarith

theorem c3_pos (hd : 3 ≤ d) : 0 < c3 d := by
  have := c2_pos hd
  have := cmu_ge_one hd
  unfold c3
  positivity

theorem ct0_pos (d : ℕ) : 0 < ct0 d := lt_of_lt_of_le one_pos (le_max_left _ _)

/-! ### The two bounds on the chain of `2 n₀` sites -/

theorem tlVar_le_at (hd : 3 ≤ d) {q : Fin d → ℝ} (hq : ∑ a, q a = 0) (t : ℝ) {n₀ : ℕ}
    (hup : (n₀ : ℝ) ≤ 200 * (d : ℝ) ^ 2 * (1 + |t|) + 1) :
    tlVar q n₀ t ≤ 100 * chi q * ((200 * (d : ℝ) ^ 2 + 3) * √(1 + |t|)) := by
  have ht := abs_nonneg t
  have h1 : (0 : ℝ) ≤ 1 + |t| := by linarith
  set lam := √(1 + |t|) with hlam
  have hl1 : 1 ≤ lam := by
    rw [hlam]; exact Real.one_le_sqrt.2 (by linarith)
  have hl2 : lam * lam = 1 + |t| := Real.mul_self_sqrt h1
  have h := tlVar_le hd hq n₀ t (lam := lam) (by linarith)
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) (chi_nonneg q)))
  have h2 : (n₀ : ℝ) / lam ≤ (200 * (d : ℝ) ^ 2 + 1) * lam := by
    rw [div_le_iff₀ (by linarith), mul_assoc, hl2]
    nlinarith [sq_nonneg (d : ℝ)]
  linarith

theorem tlVar_ge_at (hd : 3 ≤ d) {q : Fin d → ℝ} (hq : ∑ a, q a = 0) {t : ℝ} {n₀ : ℕ}
    (hA : 200 * (d : ℝ) ^ 2 * (1 + |t|) ≤ n₀)
    (hup : (n₀ : ℝ) ≤ 200 * (d : ℝ) ^ 2 * (1 + |t|) + 1) (ht0 : ct0 d ≤ |t|) :
    chi q * (c3 d * √|t| / 2) ≤ tlVar q n₀ t := by
  have hd1 : 1 ≤ d := by omega
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have ht1 : 1 ≤ |t| := (le_max_left _ _).trans ht0
  have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  have h3 : (3 : ℝ) ≤ n₀ := by
    have := mul_le_mul hd2 (by linarith : (1 : ℝ) ≤ 1 + |t|) zero_le_one (by positivity)
    linarith
  have h3' : 3 ≤ n₀ := by exact_mod_cast h3
  obtain ⟨m₀, hn⟩ : ∃ m₀, n₀ = m₀ + 3 := ⟨n₀ - 3, by omega⟩
  have hn0 : (0 : ℝ) < n₀ := by linarith
  have hkey := four_pow_ge hd1 hn hA
  have hv := vel_ge_third hd
  have hc2 := c2_pos hd
  have hK := cK_pos d
  have hmu := cmu_ge_one hd
  have hc3 := c3_pos hd
  have hN := cN_pos d
  have hmu0 : 0 < cmu d := by linarith
  -- the ends of the chain are outside the light cone
  have hε : (n₀ : ℝ) * d * Real.exp (40 * d * |t|) / 4 ^ (m₀ + 1) ≤ vel d / (2 * d) := by
    have h4 : (0 : ℝ) < 4 ^ (m₀ + 1) := by positivity
    rw [div_le_div_iff₀ h4 (by positivity)]
    have e : (n₀ : ℝ) * d * Real.exp (40 * d * |t|) * (2 * d) =
        6 * (d : ℝ) ^ 2 * n₀ * Real.exp (40 * d * |t|) / 3 := by ring
    have h1 := mul_le_mul_of_nonneg_right hv h4.le
    rw [e]
    linarith
  set σ := √|t| with hσ
  have hσ2 : σ * σ = |t| := Real.mul_self_sqrt (abs_nonneg t)
  have hσ1 : 1 ≤ σ := by rw [hσ]; exact Real.one_le_sqrt.2 ht1
  have hσ0 : 0 < σ := by linarith
  have hσ18 : 18 ≤ c3 d * σ := by
    have h18 : (18 / c3 d) ^ 2 ≤ |t| := (le_max_right _ _).trans ht0
    have : 18 / c3 d ≤ σ := by
      rw [hσ]
      refine (le_of_eq ?_).trans (Real.sqrt_le_sqrt h18)
      rw [Real.sqrt_sq (by positivity)]
    rw [div_le_iff₀ hc3] at this
    linarith
  have hlam : 0 < cmu d * σ := by positivity
  have h := tlVar_ge hd hq hn t hε hlam
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (chi_nonneg q)) h
  -- the second moment
  have hnN : (n₀ : ℝ) ≤ cN d * (σ * σ) := by
    have h1 := mul_le_mul_of_nonneg_left ht1 (by positivity : (0 : ℝ) ≤ 200 * (d : ℝ) ^ 2 + 1)
    rw [hσ2]; unfold cN; linarith
  have ht2 : t ^ 2 = (σ * σ) ^ 2 := by rw [hσ2, sq_abs]
  have hP : c2 d * (σ * σ) ≤ vel d ^ 2 * t ^ 2 / (6 * (d : ℝ) ^ 5 * n₀) := by
    rw [le_div_iff₀ (by positivity)]
    have e : c2 d * (6 * (d : ℝ) ^ 5 * cN d) = vel d ^ 2 := by
      unfold c2; field_simp
    have h6 : (0 : ℝ) ≤ c2 d * (6 * (d : ℝ) ^ 5) * (σ * σ) := by positivity
    calc c2 d * (σ * σ) * (6 * (d : ℝ) ^ 5 * n₀)
        = c2 d * (6 * (d : ℝ) ^ 5) * (σ * σ) * n₀ := by ring
      _ ≤ c2 d * (6 * (d : ℝ) ^ 5) * (σ * σ) * (cN d * (σ * σ)) :=
          mul_le_mul_of_nonneg_left hnN h6
      _ = c2 d * (6 * (d : ℝ) ^ 5 * cN d) * (σ * σ) ^ 2 := by ring
      _ = vel d ^ 2 * t ^ 2 := by rw [e, ht2]
  -- the fourth moment
  have hR : 16 * (80 * (n₀ : ℝ) ^ 2 + 32 * n₀) ≤ cK d * (σ * σ) ^ 2 := by
    have hn1 : (1 : ℝ) ≤ n₀ := by linarith
    have h1 : (n₀ : ℝ) ≤ (n₀ : ℝ) ^ 2 := by nlinarith
    have h2 : (n₀ : ℝ) ^ 2 ≤ (cN d * (σ * σ)) ^ 2 := pow_le_pow_left₀ hn0.le hnN 2
    calc 16 * (80 * (n₀ : ℝ) ^ 2 + 32 * n₀) ≤ 1792 * (n₀ : ℝ) ^ 2 := by linarith
      _ ≤ 1792 * (cN d * (σ * σ)) ^ 2 := by linarith
      _ = cK d * (σ * σ) ^ 2 := by unfold cK; ring
  have hP' : 4 * c3 d * σ ≤ vel d ^ 2 * t ^ 2 / (6 * (d : ℝ) ^ 5 * n₀) / (cmu d * σ) := by
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hP hlam.le)
    unfold c3; field_simp
  have hmu2 : 2 * cK d ≤ c2 d * cmu d ^ 2 := by
    have e : c2 d * cmu d = c2 d + 2 * cK d := by unfold cmu; field_simp
    have h1 := mul_le_mul_of_nonneg_left hmu (by positivity : 0 ≤ c2 d + 2 * cK d)
    calc 2 * cK d ≤ (c2 d + 2 * cK d) * 1 := by linarith
      _ ≤ (c2 d + 2 * cK d) * cmu d := h1
      _ = c2 d * cmu d ^ 2 := by rw [← e]; ring
  have hR' : 16 * (80 * (n₀ : ℝ) ^ 2 + 32 * n₀) / (cmu d * σ) ^ 3 ≤ 2 * c3 d * σ := by
    refine le_trans (div_le_div_of_nonneg_right hR (by positivity)) ?_
    rw [div_le_iff₀ (by positivity)]
    have e : 2 * c3 d * σ * (cmu d * σ) ^ 3 = c2 d * cmu d ^ 2 / 2 * (σ * σ) ^ 2 := by
      unfold c3; field_simp; norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

/-! ### The theorem -/

/-- thm:singlet-bond in the Temperley--Lieb picture, with explicit constants: for the
staggered charge with eigenvalues `q` of zero sum, on all chains of `2n` sites with
`n ≥ 200 d² (1 + |t|)` and in the limit `n → ∞`, the variance of the transferred charge is at
most `C χ √(1+|t|)` and, for `|t| ≥ t₀`, at least `c χ √|t|`. -/
theorem tl_diffusive (hd : 3 ≤ d) {q : Fin d → ℝ} (hq : ∑ a, q a = 0) :
    (∀ (t : ℝ) (n : ℕ), 200 * (d : ℝ) ^ 2 * (1 + |t|) ≤ n →
      tlVar q n t ≤ (200 * (200 * (d : ℝ) ^ 2 + 3) + 2) * chi q * √(1 + |t|) ∧
      (ct0 d ≤ |t| → c3 d / 8 * chi q * √|t| ≤ tlVar q n t)) ∧
    ∃ V : ℝ → ℝ, (∀ t, Tendsto (fun n => tlVar q n t) atTop (𝓝 (V t))) ∧
      ∀ t, V t ≤ (200 * (200 * (d : ℝ) ^ 2 + 3) + 2) * chi q * √(1 + |t|) ∧
        (ct0 d ≤ |t| → c3 d / 8 * chi q * √|t| ≤ V t) := by
  choose a hat ha using fun t => exists_sqrt_limit q t
  have hχ := chi_nonneg q
  have hχ2 : √(chi q) ^ 2 = chi q := Real.sq_sqrt hχ
  have core : ∀ (t x : ℝ), |x - a t| ≤ √(chi q) / 2 →
      x ^ 2 ≤ (200 * (200 * (d : ℝ) ^ 2 + 3) + 2) * chi q * √(1 + |t|) ∧
      (ct0 d ≤ |t| → c3 d / 8 * chi q * √|t| ≤ x ^ 2) := by
    intro t x hx
    set n₀ := ⌈200 * (d : ℝ) ^ 2 * (1 + |t|)⌉₊ with hn₀
    have hpos : (0 : ℝ) ≤ 200 * (d : ℝ) ^ 2 * (1 + |t|) := by positivity
    have hA : 200 * (d : ℝ) ^ 2 * (1 + |t|) ≤ n₀ := Nat.le_ceil _
    have hup : (n₀ : ℝ) ≤ 200 * (d : ℝ) ^ 2 * (1 + |t|) + 1 := (Nat.ceil_lt_add_one hpos).le
    set y := √(tlVar q n₀ t) with hy
    have hya : |y - a t| ≤ √(chi q) / 2 := sqrt_tlVar_close (by omega) q t (ha t) hA
    have hy2 : y ^ 2 = tlVar q n₀ t := Real.sq_sqrt (tlVar_nonneg _ _ _)
    have hxy : |x - y| ≤ √(chi q) := by
      have := abs_sub_le x (a t) y
      rw [abs_sub_comm (a t) y] at this
      linarith
    constructor
    · have h1 := sq_le_of_close hxy
      have h2 := tlVar_le_at hd hq t hup
      have hl1 : 1 ≤ √(1 + |t|) := Real.one_le_sqrt.2 (by linarith [abs_nonneg t])
      rw [hχ2, hy2] at h1
      have h3 : chi q ≤ chi q * √(1 + |t|) := le_mul_of_one_le_right hχ hl1
      linarith
    · intro ht0
      have h2 := tlVar_ge_at hd hq hA hup ht0
      have hσ18 : 18 ≤ c3 d * √|t| := by
        have hc3 := c3_pos hd
        have h18 : (18 / c3 d) ^ 2 ≤ |t| := (le_max_right _ _).trans ht0
        have : 18 / c3 d ≤ √|t| := by
          refine (le_of_eq ?_).trans (Real.sqrt_le_sqrt h18)
          rw [Real.sqrt_sq (by positivity)]
        rw [div_le_iff₀ hc3] at this
        linarith
      have h9 : chi q * 9 ≤ chi q * (c3 d * √|t| / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hχ
      have hy0 : 0 ≤ y := Real.sqrt_nonneg _
      have hyge : 2 * √(chi q) ≤ y := by
        by_contra hlt
        push Not at hlt
        have h4 : y ^ 2 < (2 * √(chi q)) ^ 2 := pow_lt_pow_left₀ hlt hy0 two_ne_zero
        rw [hy2, mul_pow, hχ2] at h4
        linarith
      have h3 := sq_ge_of_close hxy hyge (Real.sqrt_nonneg _)
      rw [hy2] at h3
      linarith
  refine ⟨fun t n hn => ?_, fun t => a t ^ 2, fun t => ?_, fun t => ?_⟩
  · have := core t (√(tlVar q n t)) (sqrt_tlVar_close (by omega) q t (ha t) hn)
    rwa [Real.sq_sqrt (tlVar_nonneg q n t)] at this
  · exact ((hat t).pow 2).congr fun n => Real.sq_sqrt (tlVar_nonneg q n t)
  · exact core t (a t) (by rw [sub_self, abs_zero]; positivity)

/-- **thm:singlet-bond.** The singlet-projector chain is diffusive: for `d ≥ 3`, every
unitary `J` and every Hermitian one-site charge `X` with `Xᵀ J = - J X`, the variance of the
charge transferred through the middle bond of the open chain of `2n` sites satisfies
`c χ √|t| ≤ V_n(t) ≤ C χ √(1 + |t|)` (the lower bound for `|t| ≥ t₀`) for all
`n ≥ A (1 + |t|)`, the limit `V(t) = lim_n V_n(t)` exists, and it obeys the same bounds. One may
take `A = 200 d²` and `C = 200 (200 d² + 3) + 2`. -/
theorem singletBondDiffusive : SingletBondDiffusive := by
  intro d hd
  have hd0 : (0 : ℝ) < d := by
    have : 0 < d := by omega
    exact_mod_cast this
  have hc3 := c3_pos hd
  refine ⟨c3 d / 8, 200 * (200 * (d : ℝ) ^ 2 + 3) + 2, 200 * (d : ℝ) ^ 2, ct0 d, by positivity,
    by positivity, by positivity, ct0_pos d, ?_⟩
  intro J X hJ hXh hX
  obtain ⟨q, hq, hχ, hV⟩ := transferVariance_eq hJ hXh hX
  have h := tl_diffusive hd hq
  simp only [hV, ← hχ]
  exact h

end Kpz.Singlet
