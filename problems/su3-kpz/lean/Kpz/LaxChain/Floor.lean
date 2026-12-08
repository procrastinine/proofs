import Kpz.LaxChain.FloorAbstract
import Kpz.LaxFamily.Floor
import Kpz.LaxChain.Endpoint

/-!
# thm:floor and eq:lf-floor (thm:lax-family)

The proof of thm:floor, for an `LChain`, with the overlap of the proof of thm:lax-family:
`⟨j_0, b_n⟩/χ = g λ^{n-1}`, `g = 2uκγ_s/W²`, `λ = 1-κ/W`, `W = u² + W_s`.

* `D_k`, `z = e^{-ik}`, the overlap `ovj` of Part I and their elementary identities.
* `Kpz.hasSum_overlap` (Part I, every `u`) and `hasSum_overlap` (`LConsts`): the series of the
  field `overlap` sums to `g z(z-1)/(1-λz)`, `z = e^{-ik}`. For `LConsts`, convergence needs
  `|λ| < 1`, i.e. `κ < 2W`; this follows from `κ ≤ 2W_s` (`LConsts.W_half`) and `u ≠ 0`.
  (For `γ_s = 0` the right side of eq:lf-floor is `0`.)
* `Dk_mul_norm_overlap`: `D_k |g z(z-1)/(1-λz)| = 2|u|κγ_s D_k²/(W√(κ² + W(W-κ)D_k²))`.
* `floor_exact`: the first inequality of eq:lf-floor, for every `k`, `s ≥ 1` and real `u`.
* `floor`: the second inequality of eq:lf-floor, `m_1(k) ≥ b|k|^{3/2} - Ck²` with
  `b = (2/3)^{3/2}Γ√κ/σ²`, from `Kpz.LaxFamily.lfFloorLower` (the choice of `s` and `u` in
  the proof of thm:lax-family) and the conversion `|k| - |k|³/16 ≤ D_k ≤ |k|`.
* For a chain of Part I: `floorRHS_toL` (eq:lf-floor is eq:floor-exact for the constants
  `toL c`), `Kpz.floor_exact` (eq:floor-exact), and `Kpz.floor`, eq:floor with the explicit
  constant `C_d = 20 b_d + 10√2/(d+1)` (from `floorRHS_lower`, proof of thm:floor).
-/

set_option linter.unusedSectionVars false

noncomputable section

open Real MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal

namespace Kpz

/-- The right side of eq:floor-exact:
`2|u|γ_s D_k² / (W √(1 + W(W-1)D_k²))`, `W = u² + (s+1)²/4`. -/
def floorRHS (d s : ℕ) (u k : ℝ) : ℝ :=
  2 * |u| * gam d s * Dk k ^ 2 / (Wu s u * Real.sqrt (1 + Wu s u * (Wu s u - 1) * Dk k ^ 2))

lemma Dk_nonneg (k : ℝ) : 0 ≤ Dk k := by unfold Dk; positivity

lemma Dk_sq (k : ℝ) : Dk k ^ 2 = 2 - 2 * Real.cos k := by
  unfold Dk
  rw [mul_pow, sq_abs]
  have h := Real.cos_two_mul (k / 2)
  rw [show 2 * (k / 2) = k by ring] at h
  have h2 := Real.sin_sq_add_cos_sq (k / 2)
  linarith

lemma Dk_continuous : Continuous Dk := by unfold Dk; fun_prop

lemma one_le_Wu {s : ℕ} (hs : 1 ≤ s) (u : ℝ) : 1 ≤ Wu s u := by
  unfold Wu
  have h1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have h2 : (2 : ℝ) ≤ (s : ℝ) + 1 := by linarith
  nlinarith [sq_nonneg u]

lemma z_eq (k : ℝ) :
    Complex.exp (-(k : ℂ) * Complex.I) = (Real.cos k : ℂ) - (Real.sin k : ℂ) * Complex.I := by
  rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  ring

lemma norm_z (k : ℝ) : ‖Complex.exp (-(k : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_exp]; simp

lemma norm_z_sub_one (k : ℝ) : ‖Complex.exp (-(k : ℂ) * Complex.I) - 1‖ = Dk k := by
  rw [← Real.sqrt_sq (Dk_nonneg k), ← Real.sqrt_sq (norm_nonneg _)]
  congr 1
  rw [Complex.sq_norm, z_eq, Complex.normSq_apply, Dk_sq]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  linear_combination Real.sin_sq_add_cos_sq k

lemma norm_one_sub_sq (k l : ℝ) :
    ‖1 - (l : ℂ) * Complex.exp (-(k : ℂ) * Complex.I)‖ ^ 2 = (1 - l) ^ 2 + l * Dk k ^ 2 := by
  rw [Complex.sq_norm, z_eq, Complex.normSq_apply, Dk_sq]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  linear_combination l ^ 2 * Real.sin_sq_add_cos_sq k

lemma ovj_nonpos (d s : ℕ) (u : ℝ) {n : ℤ} (hn : n ≤ 0) : ovj d s u n = 0 := by
  unfold ovj; rw [if_neg (by omega)]

lemma ovj_succ (d s : ℕ) (u : ℝ) (n : ℕ) :
    ovj d s u ((n : ℤ) + 1)
      = ((2 * u * gam d s / (Wu s u) ^ 2 * (1 - 1 / Wu s u) ^ n : ℝ) : ℂ) := by
  unfold ovj; rw [if_pos (by omega)]; simp

/-- The overlap series of the field `overlap` (proof of thm:floor): with `g = 2uγ_s/W²`,
`λ = 1-1/W`, `z = e^{-ik}`, `Σ_m z^m (ovj(m-1) - ovj(m)) = g z(z-1)/(1-λz)`. -/
theorem hasSum_overlap (d s : ℕ) (u k : ℝ) (hs : 1 ≤ s) :
    HasSum (fun m : ℤ => Complex.exp (-(k : ℂ) * Complex.I) ^ m
        * (ovj d s u (m - 1) - ovj d s u m))
      (((2 * u * gam d s / (Wu s u) ^ 2 : ℝ) : ℂ) * Complex.exp (-(k : ℂ) * Complex.I)
        * (Complex.exp (-(k : ℂ) * Complex.I) - 1)
        / (1 - ((1 - 1 / Wu s u : ℝ) : ℂ) * Complex.exp (-(k : ℂ) * Complex.I))) := by
  obtain ⟨z, hz⟩ : ∃ z, z = Complex.exp (-(k : ℂ) * Complex.I) := ⟨_, rfl⟩
  rw [← hz]
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = 2 * u * gam d s / (Wu s u) ^ 2 := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = 1 - 1 / Wu s u := ⟨_, rfl⟩
  rw [← hg, ← hl]
  have hW := one_le_Wu hs u
  have hl0 : 0 ≤ l := by
    rw [hl, sub_nonneg, div_le_one (by linarith)]; exact hW
  have hl1 : l < 1 := by
    rw [hl]; have : 0 < 1 / Wu s u := by positivity
    linarith
  have hz1 : ‖z‖ = 1 := hz ▸ norm_z k
  have hlz : ‖(l : ℂ) * z‖ < 1 := by
    rw [norm_mul, hz1, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl0]
    exact hl1
  have hne : (1 : ℂ) - l * z ≠ 0 := by
    intro h
    have h1 : (l : ℂ) * z = 1 := by linear_combination -h
    rw [h1] at hlz; simp at hlz
  have hovj : ∀ n : ℕ, ovj d s u ((n : ℤ) + 1) = (g : ℂ) * (l : ℂ) ^ n := by
    intro n; rw [ovj_succ, hg, hl]; push_cast; ring
  have o0 : ovj d s u 0 = 0 := ovj_nonpos d s u le_rfl
  have om1 : ovj d s u (-1) = 0 := ovj_nonpos d s u (by norm_num)
  have o1 : ovj d s u 1 = g := by
    have := hovj 0; simpa using this
  have hneg : HasSum (fun n : ℕ => z ^ (-((n : ℤ) + 1))
      * (ovj d s u (-((n : ℤ) + 1) - 1) - ovj d s u (-((n : ℤ) + 1)))) 0 := by
    convert hasSum_zero with n
    rw [ovj_nonpos d s u (by omega), ovj_nonpos d s u (by omega)]; ring
  have hpos : HasSum (fun n : ℕ => z ^ (n : ℤ) * (ovj d s u ((n : ℤ) - 1) - ovj d s u (n : ℤ)))
      ((g : ℂ) * z * (z - 1) / (1 - l * z)) := by
    rw [← hasSum_nat_add_iff' 2]
    have hgeo := (hasSum_geometric_of_norm_lt_one hlz).mul_left ((g : ℂ) * (1 - l) * z ^ 2)
    convert hgeo using 1
    · funext n
      have a1 : ((n + 2 : ℕ) : ℤ) - 1 = (n : ℤ) + 1 := by push_cast; ring
      have a2 : ((n + 2 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
      rw [zpow_natCast, a1, a2, hovj, hovj]
      ring
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
        zero_sub, sub_self, zpow_zero, zpow_one, o0, om1, o1]
      ring_nf
      have hne' : (1 : ℂ) - z * (l : ℂ) ≠ 0 := by rwa [mul_comm z]
      field_simp [hne'] <;> ring
  have := HasSum.of_nat_of_neg_add_one
    (f := fun m : ℤ => z ^ m * (ovj d s u (m - 1) - ovj d s u m)) hpos hneg
  rwa [add_zero] at this

/-! ### eq:floor-exact -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### eq:floor -/

lemma Dk_le_abs (k : ℝ) : Dk k ≤ |k| := by
  unfold Dk
  have := Real.abs_sin_le_abs (x := k / 2)
  rw [abs_div, abs_two] at this
  linarith

lemma Dk_ge (k : ℝ) (hk : |k| ≤ 2) : |k| - |k| ^ 3 / 16 ≤ Dk k := by
  rcases (abs_nonneg k).eq_or_lt with h0 | hpos
  · rw [← h0]; simpa using Dk_nonneg k
  have hs := Real.sin_gt_sub_cube (x := |k| / 2) (by linarith)
  have he : |Real.sin (k / 2)| = |Real.sin (|k| / 2)| := by
    rcases abs_choice k with h | h <;> rw [h]
    rw [neg_div, Real.sin_neg, abs_neg]
  unfold Dk
  rw [he]
  have := le_abs_self (Real.sin (|k| / 2))
  nlinarith [pow_nonneg (abs_nonneg k) 3]

set_option maxHeartbeats 1000000 in
/-- The right side of eq:floor-exact at `W = 1/D_k`, `s = ⌊√(8/3)/√D_k⌋`: it is at least
`b_d D_k^{3/2} - (10√2/(d+1)) D_k²` when `0 < D_k ≤ 1/400` (proof of thm:floor, with `W = 1/D_k` in
place of `W ≈ 1/|k|`). -/
lemma floorRHS_lower (d : ℕ) (k : ℝ) (hD0 : 0 < Dk k) (hD1 : Dk k ≤ 1 / 400) :
    ∃ s : ℕ, 1 ≤ s ∧ ∃ u : ℝ,
      bd d * Real.sqrt (Dk k) ^ 3 - 10 * Real.sqrt 2 / ((d : ℝ) + 1) * Dk k ^ 2
        ≤ floorRHS d s u k := by
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = Real.sqrt (Dk k) := ⟨_, rfl⟩
  rw [← hδ]
  have hδ0 : 0 < δ := hδ ▸ Real.sqrt_pos.mpr hD0
  have hDδ : Dk k = δ ^ 2 := by rw [hδ, Real.sq_sqrt hD0.le]
  have hδ1 : δ ≤ 1 / 20 := by
    rw [hδ, show (1 / 20 : ℝ) = Real.sqrt ((1 / 20) ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  obtain ⟨a, ha⟩ : ∃ a, a = Real.sqrt (8 / 3) := ⟨_, rfl⟩
  have ha2 : a ^ 2 = 8 / 3 := by rw [ha, Real.sq_sqrt (by norm_num)]
  have ha0 : 0 ≤ a := ha ▸ Real.sqrt_nonneg _
  have ha_le : a ≤ 2 := by nlinarith
  have ha_ge : 3 / 2 ≤ a := by nlinarith
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = ⌊a / δ⌋₊ := ⟨_, rfl⟩
  have hs_le : (s : ℝ) ≤ a / δ := hs ▸ Nat.floor_le (by positivity)
  have hs_gt : a / δ < (s : ℝ) + 1 := hs ▸ Nat.lt_floor_add_one _
  have hs1 : 1 ≤ s := by
    rw [hs]; apply Nat.le_floor; rw [le_div_iff₀ hδ0]; push_cast; linarith
  have hp_le : (s : ℝ) * δ ≤ a := by rwa [le_div_iff₀ hδ0] at hs_le
  have hp_gt : a < ((s : ℝ) + 1) * δ := by rwa [div_lt_iff₀ hδ0] at hs_gt
  obtain ⟨r, hr⟩ : ∃ r, r = 1 - (((s : ℝ) + 1) * δ) ^ 2 / 4 := ⟨_, rfl⟩
  have hr_ge : 1 / 3 - 2 * δ ≤ r := by
    rw [hr]
    have h1 : ((s : ℝ) + 1) * δ ≤ a + δ := by linarith
    have h2 : 0 ≤ ((s : ℝ) + 1) * δ := by positivity
    have h3 : (((s : ℝ) + 1) * δ) ^ 2 ≤ (a + δ) ^ 2 := pow_le_pow_left₀ h2 h1 2
    have h4 : a * δ ≤ 2 * δ := mul_le_mul_of_nonneg_right ha_le hδ0.le
    have h5 : δ * δ ≤ 1 / 20 * δ := mul_le_mul_of_nonneg_right hδ1 hδ0.le
    have h6 : (a + δ) ^ 2 = a ^ 2 + 2 * (a * δ) + δ * δ := by ring
    linarith
  have hr0 : 0 ≤ r := by linarith
  refine ⟨s, hs1, Real.sqrt r / δ, ?_⟩
  have hW : Wu s (Real.sqrt r / δ) = 1 / δ ^ 2 := by
    unfold Wu; rw [div_pow, Real.sq_sqrt hr0, hr]; field_simp <;> ring
  have hX : 1 + Wu s (Real.sqrt r / δ) * (Wu s (Real.sqrt r / δ) - 1) * Dk k ^ 2 = 2 - δ ^ 2 := by
    rw [hW, hDδ]; field_simp <;> ring
  unfold floorRHS
  rw [hX, hW, hDδ, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt r / δ)]
  have hγ : (s : ℝ) ^ 2 / ((d : ℝ) + 1) ≤ gam d s := by
    unfold gam
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : (0 : ℝ) ≤ s * d := by positivity
    nlinarith
  have hsq2 : Real.sqrt (2 - δ ^ 2) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by nlinarith)
  have hsqpos : 0 < Real.sqrt (2 - δ ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν = 8 / (3 * Real.sqrt 3) := ⟨_, rfl⟩
  have hν2 : ν ^ 2 = 64 / 27 := by
    rw [hν, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hν0 : 0 ≤ ν := by rw [hν]; positivity
  have hν32 : 3 / 2 ≤ ν := by
    by_contra h; push_neg at h
    have : ν ^ 2 < (3 / 2) ^ 2 := pow_lt_pow_left₀ h hν0 two_ne_zero
    norm_num at this; linarith
  have hbd : bd d = Real.sqrt 2 * ν / ((d : ℝ) + 1) := by
    rw [bd, hν, Real.sqrt_div (by norm_num) 3]
    field_simp <;> ring
  have hp : 8 / 3 - 4 * δ ≤ ((s : ℝ) * δ) ^ 2 := by
    have h1 : a - δ ≤ (s : ℝ) * δ := by linarith
    have h2 : 0 ≤ a - δ := by linarith
    have h3 := pow_le_pow_left₀ h2 h1 2
    have h4 : a * δ ≤ 2 * δ := mul_le_mul_of_nonneg_right ha_le hδ0.le
    have h6 : (a - δ) ^ 2 = a ^ 2 - 2 * (a * δ) + δ * δ := by ring
    have h7 : 0 ≤ δ * δ := by positivity
    linarith
  have hkey : ν - 10 * δ ≤ Real.sqrt r * ((s : ℝ) * δ) ^ 2 := by
    have hR0 : 0 ≤ Real.sqrt r * ((s : ℝ) * δ) ^ 2 := by positivity
    by_cases hneg : ν - 10 * δ ≤ 0
    · linarith
    push_neg at hneg
    refine (pow_le_pow_iff_left₀ hneg.le hR0 two_ne_zero).mp ?_
    have hsq : (Real.sqrt r * ((s : ℝ) * δ) ^ 2) ^ 2 = r * (((s : ℝ) * δ) ^ 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hr0]
    rw [hsq]
    have hp4 : (8 / 3 - 4 * δ) ^ 2 ≤ (((s : ℝ) * δ) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hp 2
    have hA : (1 / 3 - 2 * δ) * (8 / 3 - 4 * δ) ^ 2 ≤ r * (((s : ℝ) * δ) ^ 2) ^ 2 :=
      mul_le_mul hr_ge hp4 (by positivity) hr0
    have h1 : 3 / 2 * δ ≤ ν * δ := mul_le_mul_of_nonneg_right hν32 hδ0.le
    have h2 : δ * δ ≤ 1 / 20 * δ := mul_le_mul_of_nonneg_right hδ1 hδ0.le
    have h3 : δ * (δ * δ) ≤ 1 / 20 * (δ * δ) :=
      mul_le_mul_of_nonneg_right hδ1 (by positivity : (0 : ℝ) ≤ δ * δ)
    have e1 : (ν - 10 * δ) ^ 2 = ν ^ 2 - 20 * (ν * δ) + 100 * (δ * δ) := by ring
    have e2 : (1 / 3 - 2 * δ) * (8 / 3 - 4 * δ) ^ 2
        = 64 / 27 - 64 / 3 * δ + 48 * (δ * δ) - 32 * (δ * (δ * δ)) := by ring
    have h4 : 0 ≤ δ * (δ * δ) := by positivity
    linarith
  have e1 : 2 * (Real.sqrt r / δ) * gam d s * (δ ^ 2) ^ 2 / (1 / δ ^ 2 * Real.sqrt (2 - δ ^ 2))
      = 2 * Real.sqrt r * gam d s * δ ^ 5 / Real.sqrt (2 - δ ^ 2) := by
    field_simp <;> ring
  rw [e1]
  have e2 : 2 * Real.sqrt r * ((s : ℝ) ^ 2 / ((d : ℝ) + 1)) * δ ^ 5 / Real.sqrt 2
      ≤ 2 * Real.sqrt r * gam d s * δ ^ 5 / Real.sqrt (2 - δ ^ 2) := by
    have := gam_nonneg d s
    gcongr
  have e3 : 2 * Real.sqrt r * ((s : ℝ) ^ 2 / ((d : ℝ) + 1)) * δ ^ 5 / Real.sqrt 2
      = (2 / Real.sqrt 2) * (Real.sqrt r * ((s : ℝ) * δ) ^ 2) * δ ^ 3 / ((d : ℝ) + 1) := by
    ring
  rw [e3, Real.div_sqrt] at e2
  have e4 : Real.sqrt 2 * (ν - 10 * δ) * δ ^ 3 / ((d : ℝ) + 1)
      ≤ Real.sqrt 2 * (Real.sqrt r * ((s : ℝ) * δ) ^ 2) * δ ^ 3 / ((d : ℝ) + 1) := by
    gcongr
  have e5 : Real.sqrt 2 * (ν - 10 * δ) * δ ^ 3 / ((d : ℝ) + 1)
      = bd d * δ ^ 3 - 10 * Real.sqrt 2 / ((d : ℝ) + 1) * (δ ^ 2) ^ 2 := by
    rw [hbd]; ring
  linarith

end Kpz

set_option linter.unusedSectionVars false

noncomputable section

open Real MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal

namespace Kpz.LaxChain

/-- The right side of the first inequality of eq:lf-floor at `D = D_k`:
`2|u|κγ_s D_k² / (W √(κ² + W(W-κ)D_k²))`, `W = u² + W_s`. -/
def floorRHS (c : LConsts) (s : ℕ) (u k : ℝ) : ℝ :=
  LaxFamily.lfFloorRHS c.κ (c.W s) (c.γ s) u (Dk k)

namespace LConsts

variable (c : LConsts)

lemma Wu_gt_half (s : ℕ) (hs : 1 ≤ s) (hγ : c.γ s ≠ 0) {u : ℝ} (hu : u ≠ 0) :
    c.κ < 2 * c.Wu s u := by
  unfold Wu
  have := c.W_half s hs hγ
  have : 0 < u ^ 2 := by positivity
  linarith

lemma ovj_nonpos (s : ℕ) (u : ℝ) {n : ℤ} (hn : n ≤ 0) : c.ovj s u n = 0 := by
  unfold ovj; rw [if_neg (by omega)]

lemma ovj_succ (s : ℕ) (u : ℝ) (n : ℕ) :
    c.ovj s u ((n : ℤ) + 1)
      = ((2 * u * c.κ * c.γ s / (c.Wu s u) ^ 2 * (1 - c.κ / c.Wu s u) ^ n : ℝ) : ℂ) := by
  unfold ovj; rw [if_pos (by omega)]; simp

end LConsts

lemma Dk_sq_le_four (k : ℝ) : Dk k ^ 2 ≤ 4 := by
  rw [Dk_sq]; linarith [Real.neg_one_le_cos k]

/-- `κ² + W(W-κ)D² = (2W-κ)²D²/4 + κ²(1-D²/4) > 0` for `κ > 0`, `2W > κ`, `D² ≤ 4`. -/
lemma den_pos (κ W D : ℝ) (hκ : 0 < κ) (hW : κ < 2 * W) (hD : D ^ 2 ≤ 4) :
    0 < κ ^ 2 + W * (W - κ) * D ^ 2 := by
  have e : κ ^ 2 + W * (W - κ) * D ^ 2
      = (2 * W - κ) ^ 2 * (D ^ 2 / 4) + κ ^ 2 * (1 - D ^ 2 / 4) := by ring
  rw [e]
  rcases (show D ^ 2 / 4 ≤ 1 by linarith).lt_or_eq with h | h
  · have h1 : 0 < 1 - D ^ 2 / 4 := by linarith
    have : 0 < κ ^ 2 * (1 - D ^ 2 / 4) := by positivity
    have : 0 ≤ (2 * W - κ) ^ 2 * (D ^ 2 / 4) := by positivity
    linarith
  · rw [h, sub_self, mul_zero, add_zero, mul_one]
    exact pow_pos (by linarith) 2

/-- The overlap series of the field `overlap` (proof of thm:floor, with the
constants of the proof of thm:lax-family): with `g = 2uκγ_s/W²`, `λ = 1-κ/W`, `z = e^{-ik}`, `γ_s ≠ 0` and `u ≠ 0`,
`Σ_m z^m (ovj(m-1) - ovj(m)) = g z(z-1)/(1-λz)`. -/
theorem hasSum_overlap (c : LConsts) (s : ℕ) (u k : ℝ) (hs : 1 ≤ s) (hγ : c.γ s ≠ 0)
    (hu : u ≠ 0) :
    HasSum (fun m : ℤ => Complex.exp (-(k : ℂ) * Complex.I) ^ m
        * (c.ovj s u (m - 1) - c.ovj s u m))
      (((2 * u * c.κ * c.γ s / (c.Wu s u) ^ 2 : ℝ) : ℂ) * Complex.exp (-(k : ℂ) * Complex.I)
        * (Complex.exp (-(k : ℂ) * Complex.I) - 1)
        / (1 - ((1 - c.κ / c.Wu s u : ℝ) : ℂ) * Complex.exp (-(k : ℂ) * Complex.I))) := by
  obtain ⟨z, hz⟩ : ∃ z, z = Complex.exp (-(k : ℂ) * Complex.I) := ⟨_, rfl⟩
  rw [← hz]
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = 2 * u * c.κ * c.γ s / (c.Wu s u) ^ 2 := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = 1 - c.κ / c.Wu s u := ⟨_, rfl⟩
  rw [← hg, ← hl]
  have hW0 := c.Wu_pos s hs u
  have hWh := c.Wu_gt_half s hs hγ hu
  have hκ := c.κ_pos
  have hl1 : |l| < 1 := by
    rw [hl, abs_lt]
    have h1 : 0 < c.κ / c.Wu s u := by positivity
    have h2 : c.κ / c.Wu s u < 2 := by rw [div_lt_iff₀ hW0]; linarith
    constructor <;> linarith
  have hz1 : ‖z‖ = 1 := hz ▸ norm_z k
  have hlz : ‖(l : ℂ) * z‖ < 1 := by
    rw [norm_mul, hz1, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hl1
  have hne : (1 : ℂ) - l * z ≠ 0 := by
    intro h
    have h1 : (l : ℂ) * z = 1 := by linear_combination -h
    rw [h1] at hlz; simp at hlz
  have hovj : ∀ n : ℕ, c.ovj s u ((n : ℤ) + 1) = (g : ℂ) * (l : ℂ) ^ n := by
    intro n; rw [c.ovj_succ, hg, hl]; push_cast; ring
  have o0 : c.ovj s u 0 = 0 := c.ovj_nonpos s u le_rfl
  have om1 : c.ovj s u (-1) = 0 := c.ovj_nonpos s u (by norm_num)
  have o1 : c.ovj s u 1 = g := by
    have := hovj 0; simpa using this
  have hneg : HasSum (fun n : ℕ => z ^ (-((n : ℤ) + 1))
      * (c.ovj s u (-((n : ℤ) + 1) - 1) - c.ovj s u (-((n : ℤ) + 1)))) 0 := by
    convert hasSum_zero with n
    rw [c.ovj_nonpos s u (by omega), c.ovj_nonpos s u (by omega)]; ring
  have hpos : HasSum (fun n : ℕ => z ^ (n : ℤ) * (c.ovj s u ((n : ℤ) - 1) - c.ovj s u (n : ℤ)))
      ((g : ℂ) * z * (z - 1) / (1 - l * z)) := by
    rw [← hasSum_nat_add_iff' 2]
    have hgeo := (hasSum_geometric_of_norm_lt_one hlz).mul_left ((g : ℂ) * (1 - l) * z ^ 2)
    convert hgeo using 1
    · funext n
      have a1 : ((n + 2 : ℕ) : ℤ) - 1 = (n : ℤ) + 1 := by push_cast; ring
      have a2 : ((n + 2 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
      rw [zpow_natCast, a1, a2, hovj, hovj]
      ring
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
        zero_sub, sub_self, zpow_zero, zpow_one, o0, om1, o1]
      ring_nf
      have hne' : (1 : ℂ) - z * (l : ℂ) ≠ 0 := by rwa [mul_comm z]
      field_simp [hne'] <;> ring
  have := HasSum.of_nat_of_neg_add_one
    (f := fun m : ℤ => z ^ m * (c.ovj s u (m - 1) - c.ovj s u m)) hpos hneg
  rwa [add_zero] at this

/-- `D_k |g z(z-1)/(1-λz)|` is the right side of the first inequality of eq:lf-floor
(proof of thm:floor with the proof of thm:lax-family). -/
theorem Dk_mul_norm_overlap (c : LConsts) (s : ℕ) (u k : ℝ) (hs : 1 ≤ s) (hγ : c.γ s ≠ 0)
    (hu : u ≠ 0) :
    Dk k * ‖((2 * u * c.κ * c.γ s / (c.Wu s u) ^ 2 : ℝ) : ℂ) * Complex.exp (-(k : ℂ) * Complex.I)
        * (Complex.exp (-(k : ℂ) * Complex.I) - 1)
        / (1 - ((1 - c.κ / c.Wu s u : ℝ) : ℂ) * Complex.exp (-(k : ℂ) * Complex.I))‖
      = floorRHS c s u k := by
  have hW0 := c.Wu_pos s hs u
  have hWh := c.Wu_gt_half s hs hγ hu
  have hκ := c.κ_pos
  have hD := Dk_nonneg k
  have hγ := c.γ_nonneg s
  obtain ⟨X, hX⟩ : ∃ X, X = c.κ ^ 2 + c.Wu s u * (c.Wu s u - c.κ) * Dk k ^ 2 := ⟨_, rfl⟩
  have hX0 : 0 < X := hX ▸ den_pos _ _ _ hκ hWh (Dk_sq_le_four k)
  have hsX : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX0
  have hden : ‖1 - ((1 - c.κ / c.Wu s u : ℝ) : ℂ) * Complex.exp (-(k : ℂ) * Complex.I)‖
      = Real.sqrt X / c.Wu s u := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_one_sub_sq, ← Real.sqrt_sq hW0.le,
      ← Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hW0.le]
    congr 1
    rw [hX]; field_simp; ring
  have hWu : c.Wu s u = u ^ 2 + c.W s := rfl
  rw [norm_div, norm_mul, norm_mul, norm_z, norm_z_sub_one, hden, Complex.norm_real,
    Real.norm_eq_abs, floorRHS, LaxFamily.lfFloorRHS, ← hWu, ← hX]
  simp only [abs_div, abs_mul, abs_of_nonneg hγ, abs_of_pos hκ, abs_two,
    abs_of_pos (pow_pos hW0 2)]
  field_simp

/-! ### The first inequality of eq:lf-floor -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The first inequality of eq:lf-floor at a good fibre, for nonzero rational rapidity `q`
(proof of thm:floor with the proof of thm:lax-family). -/
theorem LFibre.floor_rat {c : LConsts} {k : ℝ} {I S : Measure ℝ} (F : LFibre c H k I S)
    (hI : I univ = ENNReal.ofReal c.ι)
    (hward : S.withDensity (fun ω => ENNReal.ofReal (ω ^ 2)) = ENNReal.ofReal (Dk k ^ 2) • I)
    (s : ℕ) (hs : 1 ≤ s) (hγ : c.γ s ≠ 0) (q : ℚ) (hq : q ≠ 0) : floorRHS c s q k ≤ m1 S := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have h1 := F.floor_abstract hI (Dk_nonneg k) hward (F.Tu s q) (F.Tu_norm s q hs)
    (fun B hB => F.TuP_comm s q B hs hB)
  rwa [F.overlap s q hs hq, (hasSum_overlap c s (q : ℝ) k hs hγ hq').tsum_eq,
    Dk_mul_norm_overlap c s (q : ℝ) k hs hγ hq'] at h1

lemma floorRHS_den_pos (c : LConsts) (s : ℕ) (hs : 1 ≤ s) (hγ : c.γ s ≠ 0) {u : ℝ} (hu : u ≠ 0)
    (k : ℝ) :
    0 < (u ^ 2 + c.W s)
      * Real.sqrt (c.κ ^ 2 + (u ^ 2 + c.W s) * (u ^ 2 + c.W s - c.κ) * Dk k ^ 2) :=
  mul_pos (c.Wu_pos s hs u)
    (Real.sqrt_pos.mpr (den_pos _ _ _ c.κ_pos (c.Wu_gt_half s hs hγ hu) (Dk_sq_le_four k)))

lemma floorRHS_continuousAt_u (c : LConsts) (s : ℕ) (hs : 1 ≤ s) (hγ : c.γ s ≠ 0) (k : ℝ)
    {u : ℝ} (hu : u ≠ 0) : ContinuousAt (fun u => floorRHS c s u k) u := by
  unfold floorRHS LaxFamily.lfFloorRHS
  have hn : Continuous (fun u : ℝ => 2 * |u| * c.κ * c.γ s * Dk k ^ 2) := by fun_prop
  have hd : Continuous (fun u : ℝ => (u ^ 2 + c.W s)
      * Real.sqrt (c.κ ^ 2 + (u ^ 2 + c.W s) * (u ^ 2 + c.W s - c.κ) * Dk k ^ 2)) := by fun_prop
  exact hn.continuousAt.div hd.continuousAt (floorRHS_den_pos c s hs hγ hu k).ne'

lemma floorRHS_continuous_k (c : LConsts) (s : ℕ) (hs : 1 ≤ s) (hγ : c.γ s ≠ 0) {u : ℝ}
    (hu : u ≠ 0) :
    Continuous (fun k => floorRHS c s u k) := by
  unfold floorRHS LaxFamily.lfFloorRHS
  have := Dk_continuous
  have hn : Continuous (fun k : ℝ => 2 * |u| * c.κ * c.γ s * Dk k ^ 2) := by fun_prop
  have hd : Continuous (fun k : ℝ => (u ^ 2 + c.W s)
      * Real.sqrt (c.κ ^ 2 + (u ^ 2 + c.W s) * (u ^ 2 + c.W s - c.κ) * Dk k ^ 2)) := by fun_prop
  exact hn.div hd (fun k => (floorRHS_den_pos c s hs hγ hu k).ne')

/-- **eq:lf-floor, first inequality**: for every `k`, `s ≥ 1` and real `u`,
`m_1(k) ≥ 2|u|κγ_s D_k² / (W √(κ² + W(W-κ)D_k²))`, `W = u² + W_s`. -/
theorem floor_exact (c : LConsts) :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (X : LChain c H) (k : ℝ) (s : ℕ) (u : ℝ), 1 ≤ s → floorRHS c s u k ≤ m1 (X.S k) := by
  intro H _ _ _ X k s u hs
  have hm0 : 0 ≤ m1 (X.S k) := integral_nonneg (fun ω => abs_nonneg ω)
  rcases eq_or_ne (c.γ s) 0 with hγ | hγ
  · simpa [floorRHS, LaxFamily.lfFloorRHS, hγ] using hm0
  rcases eq_or_ne u 0 with hu | hu
  · simpa [floorRHS, LaxFamily.lfFloorRHS, hu] using hm0
  -- every good `k'`: approximate `u` by nonzero rationals
  have hgood : ∀ k' ∈ X.good, floorRHS c s u k' ≤ m1 (X.S k') := by
    intro k' hk'
    haveI : (comap ((↑) : ℚ → ℝ) (𝓝 u)).NeBot := Rat.isDenseEmbedding_coe_real.isDenseInducing.comap_nhds_neBot u
    have ht : Tendsto (fun q : ℚ => floorRHS c s (q : ℝ) k') (comap (↑) (𝓝 u))
        (𝓝 (floorRHS c s u k')) :=
      (floorRHS_continuousAt_u c s hs hγ k' hu).tendsto.comp tendsto_comap
    have hne : ∀ᶠ q : ℚ in comap (↑) (𝓝 u), (q : ℝ) ≠ 0 :=
      tendsto_comap.eventually (eventually_ne_nhds hu)
    refine le_of_tendsto ht ?_
    filter_upwards [hne] with q hq
    exact (X.fib k' hk').floor_rat (X.I_univ k') (X.ward k') s hs hγ q (by exact_mod_cast hq)
  -- every `k`: the open set where the inequality fails is null, hence empty
  have hae : ∀ᵐ k', floorRHS c s u k' ≤ m1 (X.S k') := by
    filter_upwards [X.ae_good] with k' hk' using hgood k' hk'
  by_contra hcon
  push_neg at hcon
  have hU : IsOpen {k' | m1 (X.S k') < floorRHS c s u k'} :=
    isOpen_lt X.m1_cont (floorRHS_continuous_k c s hs hγ hu)
  have h0 : volume {k' | m1 (X.S k') < floorRHS c s u k'} = 0 := by
    rw [ae_iff] at hae; simpa only [not_le] using hae
  have hempty := (hU.measure_eq_zero_iff volume).mp h0
  have hk : k ∈ {k' | m1 (X.S k') < floorRHS c s u k'} := hcon
  rw [hempty] at hk
  exact hk

/-! ### The second inequality of eq:lf-floor -/

/-- The second inequality of eq:lf-floor in terms of `D_k` (the form used in the proof of
thm:freq-moments(iv)): there are `D₀ > 0` and `C ≥ 0` with
`m_1(k) ≥ b D_k^{3/2} - C D_k²` whenever `0 < D_k ≤ D₀`. -/
theorem floor_D (c : LConsts) : ∃ D₀ : ℝ, 0 < D₀ ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (X : LChain c H) (k : ℝ), 0 < Dk k → Dk k ≤ D₀ →
      c.bL * Real.sqrt (Dk k) ^ 3 - C * Dk k ^ 2 ≤ m1 (X.S k) := by
  obtain ⟨D₀, hD₀, C', hC'⟩ := LaxFamily.lfFloorLower c.κ c.σ c.Γ c.C8 c.W c.γ c.κ_pos c.σ_pos
    c.Γ_pos (fun s hs => ⟨c.W_pos s hs, (c.growth s hs).1, (c.growth s hs).2⟩)
  refine ⟨D₀, hD₀, |C'|, abs_nonneg _, ?_⟩
  intro H _ _ _ X k hD0 hD1
  obtain ⟨s, hs1, u, hu⟩ := hC' (Dk k) hD0 hD1
  have hfe : LaxFamily.lfFloorRHS c.κ (c.W s) (c.γ s) u (Dk k) ≤ m1 (X.S k) :=
    floor_exact c H X k s u hs1
  have hD32 : Dk k ^ ((3 : ℝ) / 2) = Real.sqrt (Dk k) ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hD0.le]; norm_num
  have hu' : c.bL * Real.sqrt (Dk k) ^ 3 - C' * Dk k ^ 2
      ≤ LaxFamily.lfFloorRHS c.κ (c.W s) (c.γ s) u (Dk k) := by
    rw [← hD32]; exact hu
  have e : C' * Dk k ^ 2 ≤ |C'| * Dk k ^ 2 :=
    mul_le_mul_of_nonneg_right (le_abs_self C') (sq_nonneg _)
  linarith

set_option maxHeartbeats 1000000 in
/-- **eq:lf-floor, second inequality** (proof of thm:lax-family): there is `C` with
`m_1(k) ≥ b|k|^{3/2} - Ck²` for every `k`, `b = (2/3)^{3/2}Γ√κ/σ²`. -/
theorem floor (c : LConsts) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (X : LChain c H) (k : ℝ), c.bL * |k| ^ ((3 : ℝ) / 2) - C * k ^ 2 ≤ m1 (X.S k) := by
  obtain ⟨D₀, hD₀, C', hC'⟩ := LaxFamily.lfFloorLower c.κ c.σ c.Γ c.C8 c.W c.γ c.κ_pos c.σ_pos
    c.Γ_pos (fun s hs => ⟨c.W_pos s hs, (c.growth s hs).1, (c.growth s hs).2⟩)
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℝ, k₀ = min D₀ 1 := ⟨_, rfl⟩
  have hk₀0 : 0 < k₀ := by rw [hk₀]; exact lt_min hD₀ one_pos
  have hk₀D : k₀ ≤ D₀ := hk₀ ▸ min_le_left _ _
  have hk₀1 : k₀ ≤ 1 := hk₀ ▸ min_le_right _ _
  have hb := c.bL_pos
  have hsk₀ : 0 < Real.sqrt k₀ := Real.sqrt_pos.mpr hk₀0
  have hC0 : 0 ≤ |C'| := abs_nonneg _
  refine ⟨c.bL + |C'| + c.bL / Real.sqrt k₀, by positivity, ?_⟩
  intro H _ _ _ X k
  have hm0 : 0 ≤ m1 (X.S k) := integral_nonneg (fun ω => abs_nonneg ω)
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt |k| := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := hr ▸ Real.sqrt_nonneg _
  have hr2 : r ^ 2 = |k| := by rw [hr, Real.sq_sqrt (abs_nonneg k)]
  have hk32 : |k| ^ ((3 : ℝ) / 2) = r ^ 3 := by
    rw [hr, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg k)]; norm_num
  have hk2 : k ^ 2 = r ^ 4 := by
    rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hr2, sq_abs]
  rw [hk32, hk2]
  rcases (abs_nonneg k).eq_or_lt with h0 | hpos
  · have : r = 0 := by rw [hr, ← h0, Real.sqrt_zero]
    rw [this]; simpa using hm0
  have hrpos : 0 < r := by rw [hr]; exact Real.sqrt_pos.mpr hpos
  by_cases hsmall : |k| ≤ k₀
  · have hDle := Dk_le_abs k
    have hDge := Dk_ge k (by linarith)
    have hk3 : |k| ^ 3 ≤ |k| := by
      have : |k| ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hD0 : 0 < Dk k := by nlinarith
    obtain ⟨s, hs1, u, hu⟩ := hC' (Dk k) hD0 (by linarith)
    have hfe : LaxFamily.lfFloorRHS c.κ (c.W s) (c.γ s) u (Dk k) ≤ m1 (X.S k) :=
      floor_exact c H X k s u hs1
    have hD32 : Dk k ^ ((3 : ℝ) / 2) = Real.sqrt (Dk k) ^ 3 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hD0.le]; norm_num
    have hu' : c.bL * Real.sqrt (Dk k) ^ 3 - C' * Dk k ^ 2
        ≤ LaxFamily.lfFloorRHS c.κ (c.W s) (c.γ s) u (Dk k) := by
      rw [← hD32]; exact hu
    have ht0 : 0 ≤ 1 - |k| ^ 2 / 16 := by nlinarith
    have hsqD : r * (1 - |k| ^ 2 / 16) ≤ Real.sqrt (Dk k) := by
      have h1 : |k| * (1 - |k| ^ 2 / 16) ≤ Dk k := by nlinarith
      have h2 : Real.sqrt (|k| * (1 - |k| ^ 2 / 16)) = r * Real.sqrt (1 - |k| ^ 2 / 16) := by
        rw [Real.sqrt_mul (abs_nonneg k), hr]
      have h3 : 1 - |k| ^ 2 / 16 ≤ Real.sqrt (1 - |k| ^ 2 / 16) :=
        Real.le_sqrt_of_sq_le (by nlinarith)
      calc r * (1 - |k| ^ 2 / 16) ≤ r * Real.sqrt (1 - |k| ^ 2 / 16) :=
            mul_le_mul_of_nonneg_left h3 hr0
        _ = Real.sqrt (|k| * (1 - |k| ^ 2 / 16)) := h2.symm
        _ ≤ Real.sqrt (Dk k) := Real.sqrt_le_sqrt h1
    have hcube : r ^ 3 * (1 - 3 * |k| ^ 2 / 16) ≤ Real.sqrt (Dk k) ^ 3 := by
      have h1 : (r * (1 - |k| ^ 2 / 16)) ^ 3 ≤ Real.sqrt (Dk k) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hsqD 3
      have h2 : r ^ 3 * (1 - 3 * |k| ^ 2 / 16) ≤ (r * (1 - |k| ^ 2 / 16)) ^ 3 := by
        rw [mul_pow]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        obtain ⟨t, ht⟩ : ∃ t, t = |k| ^ 2 / 16 := ⟨_, rfl⟩
        have ht2 : 0 ≤ t := by rw [ht]; positivity
        have ht3 : t ≤ 1 := by linarith
        have e1 : 1 - 3 * |k| ^ 2 / 16 = 1 - 3 * t := by rw [ht]; ring
        rw [e1, ← ht]
        have e2 : (1 - t) ^ 3 - (1 - 3 * t) = t * t * (3 - t) := by ring
        have e3 : 0 ≤ t * t * (3 - t) := mul_nonneg (mul_nonneg ht2 ht2) (by linarith)
        linarith
      linarith
    have hr1 : r ≤ 1 := by
      rw [hr, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    have hr3 : r ^ 3 ≤ 1 := pow_le_one₀ hr0 hr1
    have hD2 : Dk k ^ 2 ≤ r ^ 4 := by
      rw [← hk2, ← sq_abs k]; exact pow_le_pow_left₀ (Dk_nonneg k) hDle 2
    have hk4 : |k| ^ 2 = r ^ 4 := by rw [sq_abs]; exact hk2
    have e1 : c.bL * (r ^ 3 * (1 - 3 * |k| ^ 2 / 16)) ≤ c.bL * Real.sqrt (Dk k) ^ 3 :=
      mul_le_mul_of_nonneg_left hcube hb.le
    have e2 : C' * Dk k ^ 2 ≤ |C'| * r ^ 4 :=
      (mul_le_mul_of_nonneg_right (le_abs_self C') (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hD2 hC0)
    have e3 : c.bL * r ^ 3 * r ^ 4 ≤ c.bL * r ^ 4 := by
      have := mul_le_mul_of_nonneg_left hr3 (by positivity : 0 ≤ c.bL * r ^ 4)
      nlinarith
    rw [hk4] at e1
    have e4 : 0 ≤ c.bL / Real.sqrt k₀ * r ^ 4 := by positivity
    have e5 : c.bL * (r ^ 3 * (1 - 3 * r ^ 4 / 16))
        = c.bL * r ^ 3 - 3 / 16 * (c.bL * r ^ 3 * r ^ 4) := by ring
    have e6 : (c.bL + |C'| + c.bL / Real.sqrt k₀) * r ^ 4
        = c.bL * r ^ 4 + |C'| * r ^ 4 + c.bL / Real.sqrt k₀ * r ^ 4 := by ring
    have e7 : 0 ≤ c.bL * r ^ 4 := by positivity
    linarith
  · push_neg at hsmall
    have hrk : Real.sqrt k₀ < r := by rw [hr]; exact Real.sqrt_lt_sqrt hk₀0.le hsmall
    have h1 : c.bL * r ^ 3 ≤ c.bL / Real.sqrt k₀ * r ^ 4 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hsk₀]
      calc c.bL * r ^ 3 * Real.sqrt k₀ ≤ c.bL * r ^ 3 * r :=
            mul_le_mul_of_nonneg_left hrk.le (by positivity)
        _ = c.bL * r ^ 4 := by ring
    have h2 : 0 ≤ (c.bL + |C'|) * r ^ 4 := by positivity
    have e6 : (c.bL + |C'| + c.bL / Real.sqrt k₀) * r ^ 4
        = (c.bL + |C'|) * r ^ 4 + c.bL / Real.sqrt k₀ * r ^ 4 := by ring
    linarith

end Kpz.LaxChain

/-! ### The chains of Part I -/

namespace Kpz.LaxChain

/-- The first inequality of eq:lf-floor for the permutation chain is eq:floor-exact. -/
lemma floorRHS_toL (c : Consts) (s : ℕ) (u k : ℝ) :
    floorRHS (toL c) s u k = Kpz.floorRHS c.d s u k := by
  show 2 * |u| * 1 * gam c.d s * Dk k ^ 2 / ((u ^ 2 + ((s : ℝ) + 1) ^ 2 / 4)
      * Real.sqrt (1 ^ 2 + (u ^ 2 + ((s : ℝ) + 1) ^ 2 / 4) * (u ^ 2 + ((s : ℝ) + 1) ^ 2 / 4 - 1)
        * Dk k ^ 2)) = Kpz.floorRHS c.d s u k
  unfold Kpz.floorRHS Wu
  ring_nf

end Kpz.LaxChain

namespace Kpz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **thm:floor, eq:floor-exact** for a chain of Part I: for every `k`, `s ≥ 1`
and real `u`, `m_1(k) ≥ 2|u|γ_s D_k² / (W √(1 + W(W-1)D_k²))`, `W = u² + (s+1)²/4`; this is
`Kpz.LaxChain.floor_exact` through `Kpz.Chain.toL` and `floorRHS_toL`. -/
theorem floor_exact (c : Consts) :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (X : Chain c H) (k : ℝ) (s : ℕ) (u : ℝ), 1 ≤ s → floorRHS c.d s u k ≤ m1 (X.S k) := by
  intro H _ _ _ X k s u hs
  rw [← LaxChain.floorRHS_toL c s u k]
  exact LaxChain.floor_exact (LaxChain.toL c) H X.toL k s u hs

set_option maxHeartbeats 1000000 in
/-- **thm:floor, eq:floor**, with explicit constants: for every `k`,
`m_1(k) ≥ b_d |k|^{3/2} - C_d k²`, `b_d = 8√(2/3)/(3(d+1))`, `C_d = 20 b_d + 10√2/(d+1)`
(the nontrivial range is `0 < |k| ≤ k_0 = 1/400`). -/
theorem floor (c : Consts) :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (X : Chain c H) (k : ℝ),
      bd c.d * |k| ^ ((3 : ℝ) / 2)
        - (20 * bd c.d + 10 * Real.sqrt 2 / ((c.d : ℝ) + 1)) * k ^ 2 ≤ m1 (X.S k) := by
  intro H _ _ _ X k
  obtain ⟨b, hb⟩ : ∃ b, b = bd c.d := ⟨_, rfl⟩
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = 10 * Real.sqrt 2 / ((c.d : ℝ) + 1) := ⟨_, rfl⟩
  rw [← hb, ← hC₁]
  have hb0 : 0 ≤ b := by rw [hb]; unfold bd; positivity
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  have hm0 : 0 ≤ m1 (X.S k) := integral_nonneg (fun ω => abs_nonneg ω)
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = Real.sqrt |k| := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := hκ ▸ Real.sqrt_nonneg _
  have hκ2 : κ ^ 2 = |k| := by rw [hκ, Real.sq_sqrt (abs_nonneg k)]
  have hk32 : |k| ^ ((3 : ℝ) / 2) = κ ^ 3 := by
    rw [hκ, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg k)]; norm_num
  have hk2 : k ^ 2 = κ ^ 4 := by
    rw [show κ ^ 4 = (κ ^ 2) ^ 2 by ring, hκ2, sq_abs]
  rw [hk32, hk2]
  rcases (abs_nonneg k).eq_or_lt with h0 | hpos
  · have : κ = 0 := by rw [hκ, ← h0, Real.sqrt_zero]
    rw [this]; simpa using hm0
  have hκpos : 0 < κ := by rw [hκ]; exact Real.sqrt_pos.mpr hpos
  by_cases hsmall : |k| ≤ 1 / 400
  · have hDle := Dk_le_abs k
    have hDge := Dk_ge k (by linarith)
    have hk3 : |k| ^ 3 ≤ |k| := by
      have : |k| ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hD0 : 0 < Dk k := by nlinarith
    obtain ⟨s, hs1, u, hu⟩ := floorRHS_lower c.d k hD0 (by linarith)
    rw [← hb, ← hC₁] at hu
    have hfe := floor_exact c H X k s u hs1
    have ht0 : 0 ≤ 1 - |k| ^ 2 / 16 := by nlinarith
    have ht1 : 1 - |k| ^ 2 / 16 ≤ 1 := by nlinarith [sq_nonneg |k|]
    have hsqD : κ * (1 - |k| ^ 2 / 16) ≤ Real.sqrt (Dk k) := by
      have h1 : |k| * (1 - |k| ^ 2 / 16) ≤ Dk k := by nlinarith
      have h2 : Real.sqrt (|k| * (1 - |k| ^ 2 / 16)) = κ * Real.sqrt (1 - |k| ^ 2 / 16) := by
        rw [Real.sqrt_mul (abs_nonneg k), hκ]
      have h3 : 1 - |k| ^ 2 / 16 ≤ Real.sqrt (1 - |k| ^ 2 / 16) :=
        Real.le_sqrt_of_sq_le (by nlinarith)
      calc κ * (1 - |k| ^ 2 / 16) ≤ κ * Real.sqrt (1 - |k| ^ 2 / 16) :=
            mul_le_mul_of_nonneg_left h3 hκ0
        _ = Real.sqrt (|k| * (1 - |k| ^ 2 / 16)) := h2.symm
        _ ≤ Real.sqrt (Dk k) := Real.sqrt_le_sqrt h1
    have hcube : κ ^ 3 * (1 - 3 * |k| ^ 2 / 16) ≤ Real.sqrt (Dk k) ^ 3 := by
      have h1 : (κ * (1 - |k| ^ 2 / 16)) ^ 3 ≤ Real.sqrt (Dk k) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hsqD 3
      have h2 : κ ^ 3 * (1 - 3 * |k| ^ 2 / 16) ≤ (κ * (1 - |k| ^ 2 / 16)) ^ 3 := by
        rw [mul_pow]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        obtain ⟨t, ht⟩ : ∃ t, t = |k| ^ 2 / 16 := ⟨_, rfl⟩
        have ht2 : 0 ≤ t := by rw [ht]; positivity
        have ht3 : t ≤ 1 := by linarith
        have e1 : 1 - 3 * |k| ^ 2 / 16 = 1 - 3 * t := by rw [ht]; ring
        rw [e1, ← ht]
        have e2 : (1 - t) ^ 3 - (1 - 3 * t) = t * t * (3 - t) := by ring
        have e3 : 0 ≤ t * t * (3 - t) := mul_nonneg (mul_nonneg ht2 ht2) (by linarith)
        linarith
      linarith
    have hκ1 : κ ≤ 1 := by
      rw [hκ, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    have hκ3 : κ ^ 3 ≤ 1 := pow_le_one₀ hκ0 hκ1
    have hD2 : Dk k ^ 2 ≤ κ ^ 4 := by
      rw [← hk2, ← sq_abs k]; exact pow_le_pow_left₀ (Dk_nonneg k) hDle 2
    have hk4 : |k| ^ 2 = κ ^ 4 := by rw [sq_abs]; exact hk2
    have e1 : b * (κ ^ 3 * (1 - 3 * |k| ^ 2 / 16)) ≤ b * Real.sqrt (Dk k) ^ 3 :=
      mul_le_mul_of_nonneg_left hcube hb0
    have e2 : C₁ * Dk k ^ 2 ≤ C₁ * κ ^ 4 := mul_le_mul_of_nonneg_left hD2 hC₁0
    have e3 : b * κ ^ 3 * κ ^ 4 ≤ b * κ ^ 4 := by
      have := mul_le_mul_of_nonneg_left hκ3 (by positivity : 0 ≤ b * κ ^ 4)
      nlinarith
    rw [hk4] at e1
    have e4 : 0 ≤ b * κ ^ 4 := by positivity
    have e5 : b * (κ ^ 3 * (1 - 3 * κ ^ 4 / 16)) = b * κ ^ 3 - 3 / 16 * (b * κ ^ 3 * κ ^ 4) := by
      ring
    have e6 : (20 * b + C₁) * κ ^ 4 = 20 * (b * κ ^ 4) + C₁ * κ ^ 4 := by ring
    linarith
  · push_neg at hsmall
    have hκ20 : 1 / 20 < κ := by
      rw [hκ, show (1 / 20 : ℝ) = Real.sqrt ((1 / 20) ^ 2) by rw [Real.sqrt_sq]; norm_num]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num; linarith)
    have h1 : b * κ ^ 3 ≤ 20 * b * κ ^ 3 * κ := by
      have : b * κ ^ 3 * 1 ≤ b * κ ^ 3 * (20 * κ) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have h2 : 0 ≤ C₁ * κ ^ 4 := by positivity
    have e6 : (20 * b + C₁) * κ ^ 4 = 20 * b * κ ^ 3 * κ + C₁ * κ ^ 4 := by ring
    linarith

end Kpz
