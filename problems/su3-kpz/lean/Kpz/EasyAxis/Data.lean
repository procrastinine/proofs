import Kpz.EasyAxis.Row
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Bounds for the overlaps of the XXZ rows

This file contains the numerical bounds of xxz:lem:data. For `η(s+1) ≤ 1` the parameter `θ_s` is
defined by `sin θ_s = w_s = sinh(η(s+1)/2)`, and `G_s = G_s(θ_s)`, `H_s = H_s(θ_s)`.

* `rowCurrent_lt`: `G_s(θ) < 3.31/η` for every `s` and `θ` if `η ≤ 1/4`.
* `rowCurrent_bounds`: `s ≤ G_s ≤ 1.35 (s+1)`.
* `rowDefect_upper`, `rowDefect_lower`: `0.30 (s+1)² ≤ H_s ≤ 2.09 s²`.
* `eigenvalue_bounds`: the eigenvalues `ν` of the channel at `θ_s` satisfy
  `0 ≤ ν ≤ 1 - 1.84 (s+1)⁻²`.
-/

noncomputable section

open Finset

namespace Kpz.EasyAxis

/-! ### The hyperbolic sine -/

lemma convexOn_sinh : ConvexOn ℝ (Set.Ici 0) Real.sinh := by
  refine MonotoneOn.convexOn_of_deriv (convex_Ici 0) Real.continuous_sinh.continuousOn
    Real.differentiable_sinh.differentiableOn ?_
  rw [Real.deriv_sinh, interior_Ici]
  intro x hx y hy hxy
  exact Real.cosh_le_cosh.2 (by
    rw [abs_of_pos (Set.mem_Ioi.1 hx), abs_of_pos (Set.mem_Ioi.1 hy)]; exact hxy)

/-- `sinh y ≤ (c/a) y` on `[0, a]` if `sinh a ≤ c`. -/
lemma sinh_le_mul {a c y : ℝ} (ha : 0 < a) (hc : Real.sinh a ≤ c) (hy : 0 ≤ y) (hya : y ≤ a) :
    Real.sinh y ≤ c / a * y := by
  have h0 : 0 ≤ 1 - y / a := by rw [sub_nonneg, div_le_one ha]; exact hya
  have h := convexOn_sinh.2 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ha.le) h0
    (div_nonneg hy ha.le) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.sinh_zero] at h
  rw [div_mul_cancel₀ _ ha.ne'] at h
  calc Real.sinh y ≤ y / a * Real.sinh a := h
    _ ≤ y / a * c := mul_le_mul_of_nonneg_left hc (div_nonneg hy ha.le)
    _ = c / a * y := by ring

lemma sinh_one_le : Real.sinh 1 ≤ 1.1752012 := by
  rw [Real.sinh_eq]
  have h1 := Real.exp_one_lt_d9
  have h2 := Real.exp_neg_one_gt_d9
  norm_num at h1 h2 ⊢
  linarith

lemma sinh_half_le {a b c : ℝ} (hb : Real.sinh (2 * a) ≤ b) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : b ^ 2 ≤ 4 * c ^ 2 * (1 + c ^ 2)) : Real.sinh a ≤ c := by
  by_contra hlt
  have hlt := not_le.1 hlt
  have h1 := Real.cosh_sq a
  have h0 : 0 ≤ Real.sinh (2 * a) := Real.sinh_nonneg_iff.2 (by linarith)
  have h2 : Real.sinh (2 * a) ^ 2 = 4 * Real.sinh a ^ 2 * (1 + Real.sinh a ^ 2) := by
    rw [Real.sinh_two_mul, mul_pow, mul_pow, h1]; ring
  have h3 : Real.sinh (2 * a) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ h0 hb 2
  have h4 : c ^ 2 < Real.sinh a ^ 2 := pow_lt_pow_left₀ hlt hc two_ne_zero
  nlinarith [sq_nonneg c]

lemma sinh_half : Real.sinh (1 / 2) ≤ 0.5211 :=
  sinh_half_le (b := 1.1752012) (by
    rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num]; exact sinh_one_le)
    (by norm_num) (by norm_num) (by norm_num)

lemma sinh_quarter : Real.sinh (1 / 4) ≤ 0.252625 :=
  sinh_half_le (b := 0.5211) (by
    rw [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num]; exact sinh_half)
    (by norm_num) (by norm_num) (by norm_num)

/-- `y + y³/6 ≤ sinh y` for `y ≥ 0`. -/
lemma cubic_le_sinh {y : ℝ} (hy : 0 ≤ y) : y + y ^ 3 / 6 ≤ Real.sinh y := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x => Real.sinh x - (x + x ^ 3 / 6))
      (Real.cosh x - (1 + x ^ 2 / 2)) x := fun x => by
    have h := (Real.hasDerivAt_sinh x).sub
      ((hasDerivAt_id x).add ((hasDerivAt_pow 3 x).div_const 6))
    exact h.congr_deriv (by push_cast; ring)
  have hmono : MonotoneOn (fun x => Real.sinh x - (x + x ^ 3 / 6)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    have hx := Set.mem_Ioi.1 hx
    rw [(hd x).deriv]
    have h1 : Real.cosh x = 1 + 2 * Real.sinh (x / 2) ^ 2 := by
      have h2 := Real.cosh_two_mul (x / 2)
      rw [show 2 * (x / 2) = x by ring, Real.cosh_sq] at h2
      linarith
    have h2 : x / 2 ≤ Real.sinh (x / 2) := Real.self_le_sinh_iff.2 (by linarith)
    have h3 : (x / 2) ^ 2 ≤ Real.sinh (x / 2) ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
    rw [h1]; linarith
  have h := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hy) hy
  simp only [Real.sinh_zero] at h
  linarith

variable {η : ℝ} (s : ℕ)

/-! ### The largest current overlap -/

/-- `G_s(θ) ≤ (2/3) sinh η s(s+2)/w_s` (xxz:lem:data (i)). -/
theorem rowCurrent_le (hη : 0 < η) (θ : ℝ) :
    rowCurrent η s θ ≤ 2 / 3 * Real.sinh η * (s * (s + 2)) / width η s := by
  have hw := width_pos s hη
  have hW := weight_pos s hη θ
  have h1 : |Real.sin (2 * θ)| * width η s ≤ weight η s θ := by
    rw [Real.sin_two_mul, abs_mul, abs_mul, abs_two]
    unfold weight
    have h2 := Real.abs_cos_le_one θ
    have h3 := abs_nonneg (Real.sin θ)
    rw [← sq_abs (Real.sin θ)]
    nlinarith [sq_nonneg (width η s - |Real.sin θ|), mul_nonneg h3 hw.le]
  unfold rowCurrent
  rw [div_le_div_iff₀ hW hw]
  have h0 : 0 ≤ 2 / 3 * Real.sinh η * (s * ((s : ℝ) + 2)) :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.sinh_nonneg_iff.2 hη.le)) (by positivity)
  calc 2 / 3 * Real.sinh η * |Real.sin (2 * θ)| * (s * (s + 2)) * width η s
      = 2 / 3 * Real.sinh η * (s * (s + 2)) * (|Real.sin (2 * θ)| * width η s) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 h0

lemma sinh_eta_le (hη : 0 < η) (hη' : η ≤ 1 / 4) : Real.sinh η ≤ 1.0105 * η := by
  have h := sinh_le_mul (by norm_num) sinh_quarter hη.le hη'
  norm_num at h ⊢; linarith

/-- `G_s(θ) < 3.31/η` (xxz:lem:data (i)). -/
theorem rowCurrent_lt (hη : 0 < η) (hη' : η ≤ 1 / 4) (θ : ℝ) :
    rowCurrent η s θ < 3.31 / η := by
  have hw := width_pos s hη
  refine (rowCurrent_le s hη θ).trans_lt ?_
  obtain ⟨x, hx⟩ : ∃ x, x = η * ((s : ℝ) + 1) := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; positivity
  have h1 : x / 2 + (x / 2) ^ 3 / 6 ≤ width η s := by
    unfold width; rw [← hx]; exact cubic_le_sinh (by positivity)
  have h2 : η ^ 2 * (s * ((s : ℝ) + 2)) ≤ x ^ 2 := by rw [hx]; nlinarith [sq_nonneg η]
  have h3 := sinh_eta_le hη hη'
  rw [div_lt_div_iff₀ hw hη]
  have h4 : η * (2 / 3 * Real.sinh η * (s * (s + 2)) * η) ≤ η * (2 / 3 * 1.0105 * x ^ 2) := by
    calc η * (2 / 3 * Real.sinh η * (s * (s + 2)) * η)
        = 2 / 3 * Real.sinh η * (η ^ 2 * (s * (s + 2))) := by ring
      _ ≤ 2 / 3 * (1.0105 * η) * x ^ 2 := by
          refine mul_le_mul (by linarith) h2 (by positivity) (by positivity)
      _ = _ := by ring
  have h5 := le_of_mul_le_mul_left h4 hη
  refine h5.trans_lt ?_
  -- `0.6737 x² < 3.31 (x/2 + x³/48)`
  have h6 : 2 / 3 * 1.0105 * x ^ 2 < 3.31 * (x / 2 + (x / 2) ^ 3 / 6) := by
    nlinarith [mul_pos hx0 (show (0:ℝ) < 1 by norm_num), mul_nonneg hx0.le (sq_nonneg (x - 4.885))]
  linarith

/-! ### The parameter `θ_s` -/

/-- The parameter with `sin θ_s = w_s`. -/
def angle (η : ℝ) (s : ℕ) : ℝ := Real.arcsin (width η s)

section Window

variable (hη : 0 < η) (hs : η * (s + 1) ≤ 1)

include hη hs

lemma width_le : width η s ≤ 0.5211 * (η * (s + 1)) := by
  have h := sinh_le_mul (a := 1 / 2) (y := η * (s + 1) / 2) (by norm_num) sinh_half (by positivity)
    (by linarith)
  unfold width
  norm_num at h ⊢; linarith

omit hs in
lemma width_ge : η * (s + 1) / 2 ≤ width η s := Real.self_le_sinh_iff.2 (by positivity)

lemma sin_angle : Real.sin (angle η s) = width η s :=
  Real.sin_arcsin (by linarith [width_pos s hη]) (by linarith [width_le s hη hs])

lemma sin_angle_ne : Real.sin (angle η s) ≠ 0 := by
  rw [sin_angle s hη hs]; exact (width_pos s hη).ne'

lemma weight_angle : weight η s (angle η s) = 2 * width η s ^ 2 := by
  unfold weight; rw [sin_angle s hη hs]; ring

lemma cos_angle : 0.85 ≤ Real.cos (angle η s) := by
  unfold angle
  rw [Real.cos_arcsin]
  refine Real.le_sqrt_of_sq_le ?_
  have h1 := width_le s hη hs
  have h2 := (width_pos s hη).le
  nlinarith

/-- `G_s = (2/3) sinh η cos θ_s s(s+2)/w_s`. -/
lemma rowCurrent_angle : rowCurrent η s (angle η s)
    = 2 / 3 * Real.sinh η * Real.cos (angle η s) * (s * (s + 2)) / width η s := by
  have hw := width_pos s hη
  have hc := cos_angle s hη hs
  unfold rowCurrent
  rw [weight_angle s hη hs, Real.sin_two_mul, sin_angle s hη hs,
    abs_of_nonneg (mul_nonneg (by positivity) (by linarith))]
  field_simp

/-- `s ≤ G_s ≤ 1.35 (s+1)` (xxz:lem:data (iii)). -/
theorem rowCurrent_bounds (hη' : η ≤ 1 / 4) :
    (s : ℝ) ≤ rowCurrent η s (angle η s) ∧ rowCurrent η s (angle η s) ≤ 1.35 * (s + 1) := by
  have hw := width_pos s hη
  have hc := cos_angle s hη hs
  have hc1 := Real.cos_le_one (angle η s)
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have h1 := width_le s hη hs
  have h2 := width_ge s hη
  have h3 : η ≤ Real.sinh η := Real.self_le_sinh_iff.2 hη.le
  have h4 := sinh_eta_le hη hη'
  rw [rowCurrent_angle s hη hs]
  constructor
  · rw [le_div_iff₀ hw]
    have h5 : η * 0.85 ≤ Real.sinh η * Real.cos (angle η s) :=
      mul_le_mul h3 hc (by norm_num) (by linarith)
    calc (s : ℝ) * width η s ≤ s * (0.5211 * (η * (s + 1))) := mul_le_mul_of_nonneg_left h1 hs0
      _ ≤ 2 / 3 * (η * 0.85) * (s * (s + 2)) := by nlinarith [mul_nonneg hη.le hs0]
      _ ≤ 2 / 3 * (Real.sinh η * Real.cos (angle η s)) * (s * (s + 2)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  · rw [div_le_iff₀ hw]
    have h5 : Real.sinh η * Real.cos (angle η s) ≤ 1.0105 * η := by
      calc Real.sinh η * Real.cos (angle η s) ≤ Real.sinh η * 1 :=
            mul_le_mul_of_nonneg_left hc1 (by linarith)
        _ ≤ _ := by linarith
    calc 2 / 3 * Real.sinh η * Real.cos (angle η s) * (s * (s + 2))
        = 2 / 3 * (Real.sinh η * Real.cos (angle η s)) * (s * (s + 2)) := by ring
      _ ≤ 2 / 3 * (1.0105 * η) * (s * (s + 2)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ 1.35 * (s + 1) * (η * (s + 1) / 2) := by nlinarith [mul_nonneg hη.le hs0]
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

variable {κ : Type} [Fintype κ] {ν p : κ → ℝ}

lemma eigenvalue_bounds' (X : RowData s hη (angle η s) ν p) (i : κ) :
    0 ≤ ν i ∧ 1 ≤ 0.5431 * ((1 - ν i) * (s + 1) ^ 2) := by
  have hw := width_pos s hη
  have h1 := X.bottom i
  have h2 := X.gap i
  rw [weight_angle s hη hs] at h1 h2
  rw [div_self (by positivity), sub_self] at h1
  refine ⟨h1, ?_⟩
  have h3 := width_le s hη hs
  have h4 : η ≤ Real.sinh η := Real.self_le_sinh_iff.2 hη.le
  have h5 : width η s ^ 2 ≤ (0.5211 * (η * (s + 1))) ^ 2 := pow_le_pow_left₀ hw.le h3 2
  have h6 : η ^ 2 ≤ Real.sinh η ^ 2 := pow_le_pow_left₀ hη.le h4 2
  rw [div_le_iff₀ (by positivity)] at h2
  have h7 : 0 ≤ 1 - ν i := (X.lt_one i).le
  have h8 : η ^ 2 * 1 ≤ η ^ 2 * (0.5431 * ((1 - ν i) * (s + 1) ^ 2)) := by
    have h9 : η ^ 2 ≤ (1 - ν i) * (2 * (0.5211 * (η * (s + 1))) ^ 2) :=
      h6.trans (h2.trans (mul_le_mul_of_nonneg_left (by linarith) h7))
    have h10 : 0 ≤ η ^ 2 * ((1 - ν i) * (s + 1) ^ 2) := by positivity
    linarith
  exact le_of_mul_le_mul_left h8 (by positivity)

/-- `0 ≤ ν ≤ 1 - 1.84 (s+1)⁻²` for the eigenvalues at `θ_s` (xxz:lem:data (iii)). -/
theorem eigenvalue_bounds (X : RowData s hη (angle η s) ν p) (i : κ) :
    0 ≤ ν i ∧ 1.84 ≤ (1 - ν i) * (s + 1) ^ 2 := by
  obtain ⟨h1, h2⟩ := eigenvalue_bounds' s hη hs X i
  exact ⟨h1, by linarith⟩

/-- `H_s² ≤ (2.09 s²)²` (xxz:lem:data (iii)). -/
theorem rowDefect_upper (hs1 : 1 ≤ s) :
    rowDefect η s (angle η s) ≤ (2.09 * (s : ℝ) ^ 2) ^ 2 := by
  obtain ⟨κ, _, ν, p, X⟩ := rows s hη (sin_angle_ne s hη hs)
  have hw := width_pos s hη
  have hs1' : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have h1 : ∀ i ∈ univ, p i * ((1 + ν i) / (1 - ν i))
      ≤ p i * (2 * (0.5431 * (s + 1) ^ 2)) := by
    intro i _
    refine mul_le_mul_of_nonneg_left ?_ (X.nonneg i)
    have h2 := (eigenvalue_bounds' s hη hs X i).2
    have h3 := X.lt_one i
    rw [div_le_iff₀ h3]
    nlinarith
  rw [X.defect]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum h1) (by norm_num)).trans ?_
  rw [← sum_mul, X.sum]
  have hs0 : (0 : ℝ) ≤ s := by linarith
  -- `s(s+2)(s+1)² ≤ 12 s⁴` for `s ≥ 1`
  have h2 : (s : ℝ) * (s + 2) * (s + 1) ^ 2 ≤ 12 * s ^ 4 := by
    have h3 : (s : ℝ) + 2 ≤ 3 * s := by linarith
    have h4 : ((s : ℝ) + 1) ^ 2 ≤ (2 * s) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    calc (s : ℝ) * (s + 2) * (s + 1) ^ 2 ≤ s * (3 * s) * (2 * s) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left h3 hs0) h4 (by positivity) (by positivity)
      _ = _ := by ring
  calc (4 : ℝ) * ((s : ℝ) * (s + 2) / 12 * (2 * (0.5431 * ((s : ℝ) + 1) ^ 2)))
      = 4 * 0.5431 / 6 * ((s : ℝ) * (s + 2) * (s + 1) ^ 2) := by ring
    _ ≤ 4 * 0.5431 / 6 * (12 * (s : ℝ) ^ 4) := mul_le_mul_of_nonneg_left h2 (by norm_num)
    _ ≤ _ := by nlinarith [pow_nonneg hs0 4]

lemma up_le {k : ℕ} (hk : k < s) :
    up η s k ≤ 1.3811 * η ^ 2 * ((k + 1) * (s - k)) := by
  have hk' : (k : ℝ) + 1 ≤ s := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : Real.sinh (η * (k + 1)) ≤ 1.1752012 * (η * (k + 1)) := by
    have h := sinh_le_mul (y := η * (k + 1)) one_pos sinh_one_le (by positivity) (by nlinarith)
    rwa [div_one] at h
  have h2 : Real.sinh (η * (s - k)) ≤ 1.1752012 * (η * (s - k)) := by
    have h := sinh_le_mul (y := η * (s - k)) one_pos sinh_one_le
      (mul_nonneg hη.le (by linarith)) (by nlinarith)
    rwa [div_one] at h
  have h3 : 0 ≤ η * ((s : ℝ) - k) := mul_nonneg hη.le (by linarith)
  unfold up
  calc _ ≤ 1.1752012 * (η * (k + 1)) * (1.1752012 * (η * (s - k))) :=
        mul_le_mul h1 h2 (Real.sinh_nonneg_iff.2 h3) (by positivity)
    _ = 1.1752012 ^ 2 * (η * (k + 1) * (η * (s - k))) := by ring
    _ ≤ 1.3811 * (η * (k + 1) * (η * (s - k))) :=
        mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (by positivity) h3)
    _ = _ := by ring

/-- The first difference of the moments is of order `1`. -/
lemma overlap_le (hs1 : 1 ≤ s) :
    overlap η s (weight η s (angle η s)) (pos s) * (s + 1) ^ 2
      ≤ 2.7623 * (s * (s + 2) / 12) := by
  have hw := width_pos s hη
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
  have h1 : ∑ k ∈ range s, up η s k * (pos s (k + 1) - pos s k)
      ≤ 1.3811 * η ^ 2 * (s * (s + 1) * (s + 2) / 6) := by
    have h2 : ∀ n : ℕ, ∑ k ∈ range n, ((k : ℝ) + 1) * (s - k)
        = n * (n + 1) * (3 * s - 2 * n + 2) / 6 := by
      intro n; induction n with
      | zero => simp
      | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
    have h3 := h2 s
    rw [show (s : ℝ) * (s + 1) * (3 * s - 2 * s + 2) / 6 = s * (s + 1) * (s + 2) / 6 by ring] at h3
    rw [← h3, mul_sum]
    refine sum_le_sum fun k hk => ?_
    rw [show pos s (k + 1) - pos s k = 1 by unfold pos; push_cast; ring, mul_one]
    exact up_le s hη hs (mem_range.1 hk)
  have h2 := width_ge s hη
  have h3 : (η * (s + 1) / 2) ^ 2 ≤ width η s ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  unfold overlap
  rw [weight_angle s hη hs, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc _ ≤ 1.3811 * η ^ 2 * (s * (s + 1) * (s + 2) / 6) * (s + 1) ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 1.3811 * 4 / 6 * (s * (s + 1) * (s + 2)) * (η * (s + 1) / 2) ^ 2 := by ring
    _ ≤ 1.3811 * 4 / 6 * (s * (s + 1) * (s + 2)) * width η s ^ 2 :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ ≤ 2.7623 * 4 / 12 * (s * (s + 1) * (s + 2)) * width η s ^ 2 := by
        have : 0 ≤ (s : ℝ) * (s + 1) * (s + 2) * width η s ^ 2 := by positivity
        linarith
    _ = _ := by ring

/-- `(0.30 (s+1)²)² ≤ H_s²` (xxz:lem:data (iii)). -/
theorem rowDefect_lower (hs1 : 1 ≤ s) :
    (0.30 * ((s : ℝ) + 1) ^ 2) ^ 2 ≤ rowDefect η s (angle η s) := by
  obtain ⟨κ, _, ν, p, X⟩ := rows s hη (sin_angle_ne s hη hs)
  have hw := width_pos s hη
  have hs1' : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hs0 : (0 : ℝ) < s := by linarith
  have hW : weight η s (angle η s) = 2 * width η s ^ 2 := weight_angle s hη hs
  obtain ⟨P, hP⟩ : ∃ P, P = (s : ℝ) * (s + 2) / 12 := ⟨_, rfl⟩
  have hP0 : 0 < P := by rw [hP]; positivity
  have hE : ∑ i, p i * (1 - ν i) = overlap η s (weight η s (angle η s)) (pos s) := by
    have h1 := X.row.charge 0
    rw [Function.iterate_zero, id, charge_overlap] at h1
    simp only [pow_zero, mul_one] at h1
    exact_mod_cast h1.symm
  have hE' := overlap_le s hη hs hs1
  rw [← hE, ← hP] at hE'
  have hC : P ^ 2 ≤ (∑ i, p i / (1 - ν i)) * ∑ i, p i * (1 - ν i) := by
    rw [hP, ← X.sum]
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun i _ => div_nonneg (X.nonneg i) (X.lt_one i).le)
      (fun i _ => mul_nonneg (X.nonneg i) (X.lt_one i).le) fun i _ => le_of_eq ?_
    have := (X.lt_one i).ne'
    field_simp
  obtain ⟨F, hF⟩ : ∃ F, F = ∑ i, p i / (1 - ν i) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = ∑ i, p i * (1 - ν i) := ⟨_, rfl⟩
  have hF0 : 0 ≤ F := by
    rw [hF]; exact sum_nonneg fun i _ => div_nonneg (X.nonneg i) (X.lt_one i).le
  rw [← hF, ← hE] at hC
  rw [← hE] at hE'
  have h1 : P * (s + 1) ^ 2 ≤ 2.7623 * F := by
    have h2 : P * (P * (s + 1) ^ 2) ≤ P * (2.7623 * F) := by
      calc P * (P * (s + 1) ^ 2) = P ^ 2 * (s + 1) ^ 2 := by ring
        _ ≤ F * E * (s + 1) ^ 2 := mul_le_mul_of_nonneg_right hC (by positivity)
        _ = F * (E * (s + 1) ^ 2) := by ring
        _ ≤ F * (2.7623 * P) := mul_le_mul_of_nonneg_left hE' hF0
        _ = _ := by ring
    exact le_of_mul_le_mul_left h2 hP0
  have h2 : 4 * F ≤ rowDefect η s (angle η s) := by
    rw [X.defect, hF]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by norm_num)
    rw [← mul_div_assoc]
    have h3 := (eigenvalue_bounds s hη hs X i).1
    exact div_le_div_of_nonneg_right (by nlinarith [X.nonneg i]) (X.lt_one i).le
  refine le_trans ?_ h2
  have h3 : 3 / 4 * ((s : ℝ) + 1) ^ 2 ≤ s * (s + 2) := by nlinarith
  have h4 : 3 / 48 * ((s : ℝ) + 1) ^ 2 * (s + 1) ^ 2 ≤ P * (s + 1) ^ 2 :=
    mul_le_mul_of_nonneg_right (by rw [hP]; linarith) (by positivity)
  have h5 : 0 ≤ ((s : ℝ) + 1) ^ 4 := by positivity
  nlinarith

end Window

end Kpz.EasyAxis
