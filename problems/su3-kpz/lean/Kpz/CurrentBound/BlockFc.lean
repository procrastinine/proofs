import Kpz.Lax.Adjoint

/-!
# prop:block for the concrete SU(d) frame

Constants depending only on `d`:

* `C_⋆ = Cst d = 2√(12(d+5)/d)`, so that `κ(4(J+1)) √((J+1)r) ≤ λ` (eq:block-ab);
* `ε₀ = eps0B d = min(1/4, δ²)` with `δ = (1-|c_d|)/(2(C'+12))`, `C' = 8(d+1)/(d C_⋆²)`;
* `C = CblkB d = 8/(1-ρ_d)` (on `‖z‖`; `8√2/(1-ρ_d)` for the bond current, `nrm x = √2`).

`block_Fc`: for `J ≥ 2`, `r ≥ 3`, `λ = C_⋆(J+1)^{3/2}√r/s ≤ ε₀`, `(J+1)/√(s+1) ≤ ε₀`, every
`z ∈ 𝒜_I ∩ Ran P_2` satisfies `‖𝒯_I^n z‖ ≤ (ρ_d^n + C√r λ^{J/2}) ‖z‖`.
-/

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open Matrix Finset

namespace Kpz.CurrentBound

open Kpz.Lax

/-- `C_⋆ = 2√(12(d+5)/d)`. -/
def Cst (d : ℕ) : ℝ := 2 * Real.sqrt (12 * ((d : ℝ) + 5) / d)

/-- `C' = 8(d+1)/(d C_⋆²)`: `r c(2J)/(dW_0) ≤ C' λ²`. -/
def Cq (d : ℕ) : ℝ := 8 * ((d : ℝ) + 1) / ((d : ℝ) * Cst d ^ 2)

/-- `δ = (1-|c_d|)/(2(C'+12))`. -/
def dlt (d : ℕ) : ℝ := (1 - |cd d|) / (2 * (Cq d + 12))

/-- `ε₀ = min(1/4, δ²)`. -/
def eps0B (d : ℕ) : ℝ := min (1 / 4) (dlt d ^ 2)

/-- `C = 8/(1-ρ_d)`. -/
def CblkB (d : ℕ) : ℝ := 8 / (1 - rho d)

/-- `λ = C_⋆ (J+1)^{3/2} √r / s` (prop:block). -/
def lamB (d r s J : ℕ) : ℝ := Cst d * ((J : ℝ) + 1) ^ ((3 : ℝ) / 2) * Real.sqrt r / s

section Consts

variable {d : ℕ}

lemma Cst_pos (hd : 0 < d) : 0 < Cst d := by
  have : (0 : ℝ) < d := by exact_mod_cast hd
  unfold Cst; positivity

lemma Cq_nonneg : 0 ≤ Cq d := by unfold Cq; positivity

lemma dlt_pos (hd : 2 ≤ d) : 0 < dlt d := by
  have h1 := abs_cd_lt_one d hd
  have h2 := Cq_nonneg (d := d)
  unfold dlt
  apply div_pos <;> linarith

lemma dlt_le (hd : 2 ≤ d) : dlt d ≤ 1 / 24 := by
  have h1 := abs_nonneg (cd d)
  have h2 := Cq_nonneg (d := d)
  unfold dlt
  rw [div_le_iff₀ (by linarith)]
  nlinarith

lemma eps0B_pos (hd : 2 ≤ d) : 0 < eps0B d := by
  have := dlt_pos hd
  unfold eps0B; positivity

lemma CblkB_pos (hd : 2 ≤ d) : 0 < CblkB d := by
  have := rho_lt_one d hd
  unfold CblkB; apply div_pos <;> linarith

lemma rpow_three_halves {x : ℝ} (hx : 0 ≤ x) : x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add' hx (by norm_num), Real.rpow_one,
    Real.sqrt_eq_rpow]

/-- `κ(4(J+1)) ≤ C_⋆ (J+1)/(s+1)`. -/
lemma kap_le_Cst (hd : 0 < d) (s J : ℕ) :
    kap d s (4 * (J + 1)) ≤ Cst d * ((J : ℝ) + 1) / ((s : ℝ) + 1) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hc : (GlRel.cD d (4 * (J + 1) + 2) : ℝ) = (4 * (J : ℝ) + 6) * (4 * (J : ℝ) + 5 + d) := by
    unfold GlRel.cD
    rw [show 4 * (J + 1) + 2 + d - 1 = 4 * J + 5 + d by omega]
    push_cast; ring
  rw [kap_eq, hc]
  have hle : 2 * ((4 * (J : ℝ) + 6) * (4 * (J : ℝ) + 5 + d)) / d
      ≤ (12 * ((d : ℝ) + 5) / d) * ((J : ℝ) + 1) ^ 2 := by
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hd'.le
    have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    have h1 : 4 * (J : ℝ) + 6 ≤ 6 * ((J : ℝ) + 1) := by linarith
    have h2 : 4 * (J : ℝ) + 5 + d ≤ ((d : ℝ) + 5) * ((J : ℝ) + 1) := by nlinarith
    nlinarith [mul_le_mul h1 h2 (by positivity) (by positivity)]
  have hs : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  calc 2 / ((s : ℝ) + 1) * Real.sqrt (2 * ((4 * (J : ℝ) + 6) * (4 * (J : ℝ) + 5 + d)) / d)
      ≤ 2 / ((s : ℝ) + 1) * Real.sqrt ((12 * ((d : ℝ) + 5) / d) * ((J : ℝ) + 1) ^ 2) := by
        gcongr
    _ = Cst d * ((J : ℝ) + 1) / ((s : ℝ) + 1) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), Cst]
        ring

/-- eq:block-ab with `C_⋆ = Cst d`: `κ(4(J+1)) √((J+1) r) ≤ λ`. -/
lemma kap_mul_le_lamB (hd : 0 < d) {s r J : ℕ} (hs : 0 < s) :
    kap d s (4 * (J + 1)) * Real.sqrt (((J + 1 : ℕ) : ℝ) * r) ≤ lamB d r s J := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hk := kap_le_Cst hd s J
  have hC := Cst_pos hd
  have hJ1 : (0 : ℝ) ≤ (J : ℝ) + 1 := by positivity
  have h1 : Cst d * ((J : ℝ) + 1) / ((s : ℝ) + 1) ≤ Cst d * ((J : ℝ) + 1) / s := by
    apply div_le_div_of_nonneg_left (by positivity) hs' (by linarith)
  unfold lamB
  rw [rpow_three_halves hJ1]
  push_cast
  rw [Real.sqrt_mul hJ1]
  calc kap d s (4 * (J + 1)) * (Real.sqrt ((J : ℝ) + 1) * Real.sqrt r)
      ≤ Cst d * ((J : ℝ) + 1) / s * (Real.sqrt ((J : ℝ) + 1) * Real.sqrt r) := by
        gcongr; exact hk.trans h1
    _ = Cst d * (((J : ℝ) + 1) * Real.sqrt ((J : ℝ) + 1)) * Real.sqrt r / s := by ring

/-- The cost of replacing the empty sites (Step 2): `r c(2J)/(dW_0) ≤ C' λ²`. -/
lemma replace_le (hd : 0 < d) {s r J : ℕ} (hs : 0 < s) :
    (r : ℝ) * ((GlRel.cD d (2 * J) : ℝ) / ((d : ℝ) * W0 s)) ≤ Cq d * lamB d r s J ^ 2 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hC := Cst_pos hd
  set x : ℝ := (J : ℝ) + 1 with hx
  have hx1 : 1 ≤ x := by rw [hx]; have := Nat.cast_nonneg (α := ℝ) J; linarith
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hcD : (GlRel.cD d (2 * J) : ℝ) ≤ 2 * ((d : ℝ) + 1) * x ^ 2 := by
    unfold GlRel.cD
    rcases Nat.eq_zero_or_pos J with hJ | hJ
    · subst hJ; simp; positivity
    · rw [Nat.cast_mul, Nat.cast_sub (by omega)]
      push_cast
      have hJ' : (0 : ℝ) ≤ J := Nat.cast_nonneg J
      have h1 : 2 * (J : ℝ) ≤ 2 * x := by rw [hx]; linarith
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have h2 : 2 * (J : ℝ) + d - 1 ≤ ((d : ℝ) + 1) * x := by
        rw [hx]; nlinarith [mul_nonneg hJ' (sub_nonneg.mpr hd1)]
      have h3 : (0 : ℝ) ≤ 2 * (J : ℝ) + d - 1 := by
        have : (1 : ℝ) ≤ d := by exact_mod_cast hd
        linarith
      nlinarith [mul_le_mul h1 h2 h3 (by positivity)]
  have hL : lamB d r s J ^ 2 = Cst d ^ 2 * x ^ 3 * r / s ^ 2 := by
    unfold lamB
    rw [← hx, rpow_three_halves (by linarith)]
    rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hr, Real.sq_sqrt (by linarith)]
    ring
  rw [hL, W0]
  have hW : (0 : ℝ) < ((s : ℝ) + 1) ^ 2 / 4 := by positivity
  calc (r : ℝ) * ((GlRel.cD d (2 * J) : ℝ) / ((d : ℝ) * (((s : ℝ) + 1) ^ 2 / 4)))
      ≤ (r : ℝ) * (2 * ((d : ℝ) + 1) * x ^ 2 / ((d : ℝ) * (((s : ℝ) + 1) ^ 2 / 4))) := by
        gcongr
    _ ≤ (r : ℝ) * (2 * ((d : ℝ) + 1) * x ^ 3 / ((d : ℝ) * ((s : ℝ) ^ 2 / 4))) := by
        gcongr
        all_goals nlinarith
    _ = Cq d * (Cst d ^ 2 * x ^ 3 * r / s ^ 2) := by
        unfold Cq
        field_simp <;> ring

end Consts

variable {d s r : ℕ} [NeZero d]

/-- **prop:block** for the concrete frame, on the adjoint component:
for `J ≥ 2`, `r ≥ 3`, `λ = C_⋆(J+1)^{3/2}√r/s ≤ ε₀` and `(J+1)/√(s+1) ≤ ε₀`, every
`z ∈ 𝒜_I ∩ Ran P_2` obeys `‖𝒯_I^n z‖ ≤ (ρ_d^n + C√r λ^{J/2}) ‖z‖`. -/
theorem block_Fc (hd : 2 ≤ d) {J : ℕ} (hJ : 2 ≤ J) (hr : 3 ≤ r)
    (hlam : lamB d r s J ≤ eps0B d)
    (hJs : ((J : ℝ) + 1) / Real.sqrt ((s : ℝ) + 1) ≤ eps0B d)
    {z : Matrix (Big d s r) (Big d s r) ℂ} (hz : z ∈ Ac d s r) (hz2 : (Fc d s r).Pi 2 z = z)
    (n : ℕ) :
    hn (((Fc d s r).chan univ)^[n] z)
      ≤ (rho d ^ n + CblkB d * Real.sqrt r * lamB d r s J ^ ((J : ℝ) / 2)) * hn z := by
  have hd0 : 0 < d := by omega
  have hε14 : eps0B d ≤ 1 / 4 := min_le_left _ _
  have hεδ : eps0B d ≤ dlt d ^ 2 := min_le_right _ _
  have hδ := dlt_pos hd
  have hδ1 := dlt_le hd
  -- `s` is large
  have hsq : 4 * ((J : ℝ) + 1) ≤ Real.sqrt ((s : ℝ) + 1) := by
    have hpos : 0 < Real.sqrt ((s : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have := hJs.trans hε14
    rw [div_le_iff₀ hpos] at this
    linarith
  have hs16 : 16 * ((J : ℝ) + 1) ^ 2 ≤ (s : ℝ) + 1 := by
    have h := mul_self_le_mul_self (by positivity) hsq
    rw [Real.mul_self_sqrt (by positivity)] at h
    nlinarith
  have hJs' : 2 * J < s := by
    have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    have : (2 * J : ℝ) < s := by nlinarith
    exact_mod_cast this
  have hs2 : 2 ≤ s := by omega
  have hs0 : 0 < s := by omega
  -- `λ` and `μ = √λ`
  have hL0 : 0 < lamB d r s J := by
    have := Cst_pos hd0
    have hr' : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    have hs' : (0 : ℝ) < s := by exact_mod_cast hs0
    unfold lamB; positivity
  set L := lamB d r s J with hL
  set μ := Real.sqrt L with hμdef
  have hμ0 : 0 < μ := Real.sqrt_pos.mpr hL0
  have hμδ : μ ≤ dlt d := by
    rw [hμdef, ← Real.sqrt_sq hδ.le]; exact Real.sqrt_le_sqrt (hlam.trans hεδ)
  have hμ : μ ≤ 1 / 2 := hμδ.trans (by linarith)
  have hμsq : μ ^ 2 = L := Real.sq_sqrt hL0.le
  have hμJ : μ ^ J = L ^ ((J : ℝ) / 2) := by
    rw [hμdef, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    ring_nf
  have hκ : kap d s (4 * (J + 1)) * Real.sqrt (((J + 1 : ℕ) : ℝ) * r) ≤ μ ^ 2 := by
    rw [hμsq]; exact kap_mul_le_lamB hd0 hs0
  -- Step 2
  set ε₂ : ℝ := 4 * (J : ℝ) / Real.sqrt ((s : ℝ) + 1) with hε₂
  have hε₂0 : 0 ≤ ε₂ := by positivity
  have hH2 : ∀ S : Finset (Fin r), S.card ≤ J → ∀ z ∈ Ac d s r, (Fc d s r).PS S z = z →
      hn ((Fc d s r).PS S ((Fc d s r).chan S z) - ((cd d : ℝ) : ℂ) • z) ≤ ε₂ * hn z :=
    fun S hS z hz hPz => hH2_Fc hs2 J hJs' S hS hz hPz
  -- the contraction rate
  have hρ : |cd d| + ((r : ℝ) * ((GlRel.cD d (2 * J) : ℝ) / ((d : ℝ) * W0 s)) + ε₂ + 8 * μ)
      ≤ rho d := by
    have h1 := replace_le (r := r) (J := J) hd0 hs0
    have hL1 : L ≤ 1 := by linarith
    have hL2 : L ^ 2 ≤ dlt d := by nlinarith
    have h1' : (r : ℝ) * ((GlRel.cD d (2 * J) : ℝ) / ((d : ℝ) * W0 s)) ≤ Cq d * dlt d :=
      h1.trans (mul_le_mul_of_nonneg_left hL2 Cq_nonneg)
    have h2 : ε₂ ≤ 4 * dlt d := by
      have hpos : 0 < Real.sqrt ((s : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      have : ε₂ ≤ 4 * (((J : ℝ) + 1) / Real.sqrt ((s : ℝ) + 1)) := by
        rw [hε₂, mul_div_assoc]
        gcongr; linarith
      nlinarith
    have hδd : Cq d * dlt d + 12 * dlt d = (1 - |cd d|) / 2 := by
      unfold dlt
      have : Cq d + 12 ≠ 0 := by have := Cq_nonneg (d := d); linarith
      field_simp <;> ring
    unfold rho
    linarith
  have hb := (Fc d s r).block_abstract J hJ hμ0 hμ hε₂0 hκ (Ac d s r)
    (fun z hz => Ac_VComm hz) (fun z hz => Ac_chan univ hz) (fun S z hz => Ac_PS S hz) hH2 hρ
    (rho_lt_one d hd) hz hz2 n
  refine hb.trans (le_of_eq ?_)
  rw [hμJ, CblkB]
  ring

end Kpz.CurrentBound
