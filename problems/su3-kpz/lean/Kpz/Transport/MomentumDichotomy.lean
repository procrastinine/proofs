import Kpz.Transport.MomentumRow
import Kpz.ZeroMomentum.TwoSided

/-! The finite-rapidity scale constraint and its two complementary lower bounds. -/

noncomputable section
open Matrix Real MeasureTheory
namespace Kpz.Transport

open Kpz.Setting Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

/-- A rapidity row at the matched value `u = (s+1)/2`. -/
theorem momentum_row_scale (hdim : 2 ≤ d) (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0)
    (k : ℝ) (s : ℕ) (hs : 1 ≤ s) {h : ℝ} (hh : 0 < h)
    (hcut : ((s : ℝ) + 1)^2 * Dk k ≤ 2) :
    (s : ℝ) / ((d : ℝ) + 1) ≤ s ^ 2 * Real.sqrt (psi (Ik q k) h) + rbar (Ik q k) h := by
  have hrow := momentum_row hdim hqH hq0 hq k hs (((s : ℝ) + 1) / 2) hh
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hd : (2 : ℝ) ≤ d := by exact_mod_cast hdim
  obtain ⟨W, hW⟩ : ∃ W, W = Wu s (((s : ℝ) + 1) / 2) := ⟨_, rfl⟩
  have hWv : W = ((s : ℝ) + 1) ^ 2 / 2 := by rw [hW]; unfold Wu; ring
  rw [← hW] at hrow
  have hW1 : 1 ≤ W := by rw [hWv]; nlinarith
  have hW0 : 0 < W := by linarith
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = gam d s := ⟨_, rfl⟩
  rw [← hγ] at hrow
  have hsd : 0 ≤ (s : ℝ) * (d : ℝ) * ((s : ℝ) - 1) :=
    mul_nonneg (by positivity) (by linarith)
  have hsd' : 0 ≤ (s : ℝ) * ((d : ℝ) - 1) := mul_nonneg (by positivity) (by linarith)
  have hγle : γ ≤ (s : ℝ) ^ 2 := by
    rw [hγ]; unfold gam
    rw [div_le_iff₀ (by positivity)]; linarith
  have hγge : (s : ℝ) * ((s : ℝ) + 1) / ((d : ℝ) + 1) ≤ γ := by
    rw [hγ]; unfold gam
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  have hγ0 : 0 ≤ γ := le_trans (by positivity) hγge
  -- the three terms of the row inequality
  have hL : 2 * |((s : ℝ) + 1) / 2| * γ / W ^ 2 = 4 * γ / ((s : ℝ) + 1) ^ 3 := by
    rw [abs_of_pos (by positivity), hWv]; field_simp <;> ring
  have hsqrt : Real.sqrt ((1 + (1 - 1 / W)) * γ / W) ≤ 2 * s / ((s : ℝ) + 1) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have e1 : (1 + (1 - 1 / W)) * γ / W ≤ 2 * γ / W := by
      apply div_le_div_of_nonneg_right _ hW0.le
      have : 0 ≤ 1 / W * γ := by positivity
      linarith
    have e2 : 2 * γ / W ≤ (2 * s / ((s : ℝ) + 1)) ^ 2 := by
      rw [hWv, div_pow]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_right hγle (sq_nonneg ((s : ℝ) + 1))
      nlinarith
    linarith
  have hR : 0 ≤ rbar (Ik q k) h := integral_nonneg fun _ => inv_nonneg.mpr (abs_nonneg _)
  have hΨ := Real.sqrt_nonneg (psi (Ik q k) h)
  have hlam : ‖1 - ((1 - 1 / W : ℝ) : ℂ) * Complex.exp (-(k : ℂ) * Complex.I)‖
      ≤ 4 / ((s : ℝ) + 1)^2 := by
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp
    rw [norm_one_sub_sq, show 1 - (1 - 1 / W) = 1/W by ring]
    have hl : 1 - 1 / W ≤ 1 := by have := one_div_pos.mpr hW0; linarith
    have hlD := mul_le_mul_of_nonneg_right hl (sq_nonneg (Dk k))
    have hDs : Dk k ≤ 2 / ((s : ℝ) + 1)^2 := (le_div_iff₀ (by positivity)).mpr (by linarith)
    have hDs2 := pow_le_pow_left₀ (Dk_nonneg k) hDs 2
    rw [hWv]; field_simp at hDs2 ⊢; nlinarith [mul_le_mul_of_nonneg_right hlD (sq_nonneg (((s : ℝ)+1)^2))]
  rw [hL] at hrow
  have hrow' := hrow.trans (add_le_add (mul_le_mul_of_nonneg_right hsqrt hΨ)
    (mul_le_mul_of_nonneg_right hlam hR))
  have hs0 : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  -- multiply by `(s+1)²/2`
  have h2 : 2 * γ / ((s : ℝ) + 1) ≤ s * ((s : ℝ) + 1) * Real.sqrt (psi (Ik q k) h) + 2 * rbar (Ik q k) h := by
    have e := mul_le_mul_of_nonneg_left hrow'
      (by positivity : (0 : ℝ) ≤ ((s : ℝ) + 1) ^ 2 / 2)
    have l : ((s : ℝ) + 1) ^ 2 / 2 * (4 * γ / ((s : ℝ) + 1) ^ 3) = 2 * γ / ((s : ℝ) + 1) := by
      field_simp <;> ring
    have r : ((s : ℝ) + 1) ^ 2 / 2 * (2 * s / ((s : ℝ) + 1) * Real.sqrt (psi (Ik q k) h)
        + 4 / ((s : ℝ) + 1) ^ 2 * rbar (Ik q k) h)
        = s * ((s : ℝ) + 1) * Real.sqrt (psi (Ik q k) h) + 2 * rbar (Ik q k) h := by
      field_simp <;> ring
    rw [l, r] at e; exact e
  have h3 : 2 * s / ((d : ℝ) + 1) ≤ 2 * γ / ((s : ℝ) + 1) := by
    rw [div_le_div_iff₀ (by positivity) hs0]
    have hγge' : (s : ℝ) * ((s : ℝ) + 1) ≤ γ * ((d : ℝ) + 1) := by
      rw [div_le_iff₀ (by positivity)] at hγge; exact hγge
    linarith
  have h4 : s * ((s : ℝ) + 1) * Real.sqrt (psi (Ik q k) h) ≤ 2 * s ^ 2 * Real.sqrt (psi (Ik q k) h) := by
    apply mul_le_mul_of_nonneg_right _ hΨ; nlinarith
  rw [mul_div_assoc] at h3
  linarith only [h2, h3, h4]

/-- The dichotomy in a form which includes vanishing interval mass and vanishing dispersion. -/
theorem momentum_dichotomy (hd : 2 ≤ d) (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0)
    {k h : ℝ} (hh : 0 < h) (hD : Dk k ≤ 1 / 2) (hΨ : psi (Ik q k) h ≤ 2 * csharp d) :
    1 ≤ 4 * ((d : ℝ)+1) * Real.sqrt (2 * Dk k) * rbar (Ik q k) h ∨
      csharp d ≤ Real.sqrt (psi (Ik q k) h) * rbar (Ik q k) h := by
  let a := Real.sqrt (psi (Ik q k) h)
  let b := Real.sqrt (2 * Dk k)
  let n : ℝ := (d : ℝ) + 1
  let R := rbar (Ik q k) h
  let p := max b (2 * n * a)
  have hn : 0 < n := by dsimp [n]; positivity
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hR : 0 ≤ R := integral_nonneg fun _ => inv_nonneg.mpr (abs_nonneg _)
  have hbsq : b^2 = 2 * Dk k := Real.sq_sqrt (mul_nonneg (by norm_num) (Dk_nonneg k))
  have hpa : 2 * n * a ≤ p := le_max_right _ _
  have hpb : b ≤ p := le_max_left _ _
  have hp1 : p ≤ 1 := by
    apply max_le
    · dsimp [b]; rw [Real.sqrt_le_iff]; constructor <;> linarith
    · have haa : a ≤ 1/(2*n) := by
        rw [show a = Real.sqrt (psi (Ik q k) h) from rfl, Real.sqrt_le_iff]
        refine ⟨by positivity, hΨ.trans (le_of_eq ?_)⟩
        unfold csharp n; field_simp <;> ring
      rw [le_div_iff₀ (by positivity)] at haa; linarith
  have choose (s : ℕ) (hs : 1 ≤ s) (hsp : (s : ℝ)*p ≤ 1) :
      (s : ℝ) ≤ 2*n*R := by
    have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
    have hsb : (s : ℝ)*b ≤ 1 := (mul_le_mul_of_nonneg_left hpb (by positivity)).trans hsp
    have hsq := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg s) hb) hsb 2
    have hbound := mul_le_mul_of_nonneg_right (show ((s : ℝ)+1)^2 ≤ 4*(s:ℝ)^2 by nlinarith)
      (Dk_nonneg k)
    have hcut : ((s:ℝ)+1)^2 * Dk k ≤ 2 := by
      rw [mul_pow, hbsq] at hsq; nlinarith
    have hrow := momentum_row_scale hd hqH hq0 hq k s hs hh hcut
    change (s:ℝ)/n ≤ (s:ℝ)^2*a+R at hrow
    have hsa := (mul_le_mul_of_nonneg_left hpa (Nat.cast_nonneg s)).trans hsp
    have hsa' := mul_le_mul_of_nonneg_right hsa (Nat.cast_nonneg s)
    rw [div_le_iff₀ hn] at hrow; nlinarith
  have hp : 0 < p := by
    by_contra! h
    obtain ⟨s, hs⟩ := exists_nat_gt (max 1 (2*n*R))
    have hs' : (1:ℝ) < s := (le_max_left _ _).trans_lt hs
    have hsn : 1 ≤ s := by exact_mod_cast hs'.le
    have hbad := choose s hsn ((mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg s) h).trans zero_le_one)
    linarith [le_max_right 1 (2*n*R)]
  let x := 1 / p
  have hx : 1 ≤ x := (le_div_iff₀ hp).mpr (by linarith)
  let s := ⌊x⌋₊
  have hs : 1 ≤ s := Nat.le_floor (by simpa using hx)
  have hsx : (s:ℝ) ≤ x := Nat.floor_le (by linarith)
  have hsp := (le_div_iff₀ hp).mp hsx
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hxs : x ≤ 2*s := by linarith [Nat.lt_floor_add_one x]
  have hbound := choose s hs hsp
  have hwide : 1 ≤ 4*n*p*R := by
    have hx' : 1/p ≤ 4*n*R := by change x ≤ _; linarith
    have := (div_le_iff₀ hp).mp hx'; linarith
  by_cases h : 2*n*a ≤ b
  · left; change 1 ≤ 4*n*b*R; simpa only [p, max_eq_left h] using hwide
  · right; have hwide' := hwide
    rw [show p = 2*n*a from max_eq_right (le_of_not_ge h)] at hwide'
    change 1 / (8*n^2) ≤ a*R
    rw [div_le_iff₀ (by positivity)]; nlinarith

end Kpz.Transport
