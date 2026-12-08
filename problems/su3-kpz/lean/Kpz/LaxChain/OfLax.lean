import Kpz.LaxChain.Floor
import Kpz.LaxChain.KappaBound
import Kpz.LaxFamily.Perm

/-!
# The constants of `LConsts` determined by a Lax family

The results of `Kpz/LaxChain/` are proved for an abstract chain `LChain c` with constants
`c : LConsts`. For the chain of a two-eigenvalue Lax family (thm:lax-family) part of
`c` is fixed by the Lax operators alone: `κ = ½κ_X²c_V C_adj`, `W_s` of (R1),
`γ_s = c_{Aux_s}/c_V` and the growth constants `σ`, `Γ` of (R8); this file builds that part.
The remaining constants (`ι = ‖j_0‖²/χ`, `ρ`, the window and one-row constants, `p_s` and `C_fr`
of (R7), the block and localization constants, `s₀`) come with the construction of the chain from
the Lax family and are collected in `ChainConsts`.

* `lax_gamma_nonneg`, `lax_kappa_pos`: `γ_s ≥ 0`, `κ > 0`.
* `toLConsts F hF hy K`: the constants of `LConsts`; the field `W_half` (`κ ≤ 2W_s`, needed for
  the floor series, proof of thm:lax-family) is `kappa_le_two_W`, from (R1).
* `growth_coeff_unique`: the leading coefficients in (R8) are determined by `W` and `γ`.
* `perm_constants`: for the permutation chain (`Kpz.LaxFamily.permLaxFamily`, after def:lax-family), the
  floor constant `b = (2/3)^{3/2}Γ√κ/σ²` of eq:lf-floor is `b_d = 8√(2/3)/(3(d+1))` of eq:floor,
  and the first inequality of eq:lf-floor is eq:floor-exact.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix

namespace Kpz.LaxChain

open Kpz.LaxFamily

/-- The constants of `LConsts` that are not determined by the Lax operators: they come with the
construction of the chain (proof of thm:lax-family). -/
structure ChainConsts where
  /-- `ι = ‖j_0‖²/χ`. -/
  ι : ℝ
  ι_pos : 0 < ι
  /-- `ρ = (1+|c_adj|)/2`. -/
  ρ : ℝ
  ρ_pos : 0 < ρ
  ρ_lt_one : ρ < 1
  /-- Coefficient of the one-row and mixed-overlap bounds. -/
  A : ℝ
  A_pos : 0 < A
  /-- Window constant. -/
  CW : ℝ
  CW_pos : 0 < CW
  /-- `p_s` and `C_fr` of (R7). -/
  p : ℕ → ℝ
  Cfr : ℝ
  p_nonneg : ∀ s, 0 ≤ p s
  p_le_one : ∀ s, 1 ≤ s → p s ≤ 1
  p_le : ∀ s, 1 ≤ s → p s ≤ Cfr / (s : ℝ) ^ 2
  Cstar : ℝ
  Cblk : ℝ
  eps0 : ℝ
  Cloc : ℝ
  s0 : ℕ
  Cstar_pos : 0 < Cstar
  Cblk_nonneg : 0 ≤ Cblk
  eps0_pos : 0 < eps0
  Cloc_pos : 0 < Cloc
  one_le_s0 : 1 ≤ s0

/-- `c_π ≥ 0` for every representation (when `N ≥ 1`); on the zero space `c_π = 0`. -/
lemma Rep.cT_nonneg_of {N : ℕ} {𝔤 : LieAlg N} {α : Type*} [Fintype α] [DecidableEq α]
    (A : Rep 𝔤 α) (b : Fin N) : 0 ≤ A.cT := by
  rcases isEmpty_or_nonempty α with h | h
  · have e := A.trace_orth b b
    simp only [ite_true] at e
    have h0 : ntr (A.T b * A.T b) = 0 := by simp [ntr]
    have h1 : (A.cT : ℂ) = 0 := e.symm.trans h0
    exact (Complex.ofReal_eq_zero.mp h1).ge
  · exact A.cT_nonneg b

variable {N n : ℕ} {S : Setting N n} {ι : ℕ → Type} [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)]

/-- `γ_s = c_{Aux_s}/c_V ≥ 0` (for a nonzero charge `y`, so that `N ≥ 1`). -/
lemma lax_gamma_nonneg (F : LaxData S ι) {y : Fin N → ℝ} (hy : y ≠ 0) (s : ℕ) :
    0 ≤ F.γ s := by
  obtain ⟨b, -⟩ := Function.ne_iff.mp hy
  exact div_nonneg (Rep.cT_nonneg_of _ b) S.cV_pos.le

/-- `κ = ½κ_X²c_V C_adj > 0`. -/
lemma lax_kappa_pos (F : LaxData S ι) (hκX : 0 < F.κX) : 0 < F.κ := by
  unfold LaxData.κ
  have := S.cV_pos
  have := S.𝔤.Cadj_pos
  positivity

/-- The constants of `LConsts` for the chain of a two-eigenvalue Lax family `F` with nonzero
charge `y`: `κ`, `W_s`, `γ_s` and `σ`, `Γ` of (R8) from `F`, the others from `K`. -/
def toLConsts (F : LaxData S ι) {y : Fin N → ℝ} (hF : IsLaxFamily y F) (hy : y ≠ 0)
    (K : ChainConsts) : LConsts where
  ι := K.ι
  ι_pos := K.ι_pos
  ρ := K.ρ
  ρ_pos := K.ρ_pos
  ρ_lt_one := K.ρ_lt_one
  A := K.A
  A_pos := K.A_pos
  CW := K.CW
  CW_pos := K.CW_pos
  p := K.p
  Cfr := K.Cfr
  p_nonneg := K.p_nonneg
  p_le_one := K.p_le_one
  p_le := K.p_le
  Cstar := K.Cstar
  Cblk := K.Cblk
  eps0 := K.eps0
  Cloc := K.Cloc
  s0 := K.s0
  Cstar_pos := K.Cstar_pos
  Cblk_nonneg := K.Cblk_nonneg
  eps0_pos := K.eps0_pos
  Cloc_pos := K.Cloc_pos
  one_le_s0 := K.one_le_s0
  κ := F.κ
  κ_pos := lax_kappa_pos F hF.κX_pos
  W := F.W
  γ := F.γ
  W_pos := fun s hs => (hF.r1 s hs).1
  W_half := fun s hs hγ => kappa_le_two_W F hF.r1 hy s hs hγ
  γ_nonneg := lax_gamma_nonneg F hy
  σ := hF.r8.choose
  Γ := hF.r8.choose_spec.choose
  C8 := hF.r8.choose_spec.choose_spec.choose
  σ_pos := hF.r8.choose_spec.choose_spec.choose_spec.1
  Γ_pos := hF.r8.choose_spec.choose_spec.choose_spec.2.1
  growth := hF.r8.choose_spec.choose_spec.choose_spec.2.2

/-- The leading coefficient of a sequence with `f(s) = a s² + O(s)` is unique. -/
lemma growth_coeff_unique {f : ℕ → ℝ} {a a' C C' : ℝ}
    (h : ∀ s : ℕ, 1 ≤ s → |f s - a * (s : ℝ) ^ 2| ≤ C * s)
    (h' : ∀ s : ℕ, 1 ≤ s → |f s - a' * (s : ℝ) ^ 2| ≤ C' * s) : a = a' := by
  by_contra hne
  have hpos : 0 < |a - a'| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨s, hs⟩ := exists_nat_gt (max 1 ((C + C') / |a - a'|))
  have hs1 : (1 : ℝ) < s := lt_of_le_of_lt (le_max_left _ _) hs
  have hsN : 1 ≤ s := by exact_mod_cast hs1.le
  have hs2 : (C + C') / |a - a'| < s := lt_of_le_of_lt (le_max_right _ _) hs
  have e1 := h s hsN
  have e2 := h' s hsN
  have tri : |a - a'| * (s : ℝ) ^ 2 ≤ (C + C') * s := by
    have e : (f s - a' * (s : ℝ) ^ 2) - (f s - a * (s : ℝ) ^ 2) = (a - a') * (s : ℝ) ^ 2 := by
      ring
    have h3 : |(f s - a' * (s : ℝ) ^ 2) - (f s - a * (s : ℝ) ^ 2)|
        ≤ |f s - a' * (s : ℝ) ^ 2| + |f s - a * (s : ℝ) ^ 2| := abs_sub _ _
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (s : ℝ) ^ 2)] at h3
    linarith
  rw [div_lt_iff₀ hpos] at hs2
  nlinarith [mul_lt_mul_of_pos_left hs2 (by linarith : (0 : ℝ) < s)]

/-- **Sanity check with the permutation chain** (after def:lax-family): for the Lax family of
`Kpz.LaxFamily.permLaxFamily` (defining representation of `SU(d)`, swap bond, nonzero real
charge), whatever the chain constants `K`, the floor constant `b = (2/3)^{3/2}Γ√κ/σ²` of
eq:lf-floor is `b_d` of eq:floor, and the first inequality of eq:lf-floor (`floorRHS`) is
eq:floor-exact (`Kpz.floorRHS`). -/
theorem perm_constants {d N : ℕ} (S : Setting N d) (hS : IsDefiningSU S) (hP : S.h = swapM)
    (y : Fin N → ℝ) (hy : y ≠ 0) (K : ChainConsts) :
    ∃ (ι : ℕ → Type) (_ : ∀ s, Fintype (ι s)) (_ : ∀ s, DecidableEq (ι s)) (F : LaxData S ι)
      (hF : IsLaxFamily y F), (toLConsts F hF hy K).bL = bd d ∧
      ∀ s u k, floorRHS (toLConsts F hF hy K) s u k = Kpz.floorRHS d s u k := by
  obtain ⟨ι, i1, i2, F, hF, -, -, -, hW, hκ, hγ⟩ := permLaxFamily d N S hS hP y hy
  refine ⟨ι, i1, i2, F, hF, ?_, ?_⟩
  · obtain ⟨hσ, hΓ, hgr⟩ := hF.r8.choose_spec.choose_spec.choose_spec
    -- `σ² = 1/4`
    have hσ2 : hF.r8.choose ^ 2 = 1 / 4 := by
      refine growth_coeff_unique (f := F.W) (C := hF.r8.choose_spec.choose_spec.choose) (C' := 1)
        (fun s hs => (hgr s hs).1) (fun s hs => ?_)
      have h1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
      rw [hW s, show ((s : ℝ) + 1) ^ 2 / 4 - 1 / 4 * (s : ℝ) ^ 2 = (2 * s + 1) / 4 by ring,
        abs_of_nonneg (by positivity)]
      linarith
    have hσ' : hF.r8.choose = 1 / 2 := by
      have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
      rw [← Real.sqrt_sq hσ.le, hσ2, show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num,
        Real.sqrt_sq h0]
    -- `Γ = 1/(d+1)`
    have hΓ' : hF.r8.choose_spec.choose = 1 / ((d : ℝ) + 1) := by
      refine growth_coeff_unique (f := F.γ) (C := hF.r8.choose_spec.choose_spec.choose)
        (C' := 1) (fun s hs => (hgr s hs).2) (fun s hs => ?_)
      have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
      rw [hγ s]
      have e : (s : ℝ) * ((s : ℝ) + d) / ((d : ℝ) + 1) - 1 / ((d : ℝ) + 1) * (s : ℝ) ^ 2
          = s * d / (d + 1) := by field_simp; ring
      rw [e, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
      nlinarith
    have h32 : (2 / 3 : ℝ) ^ ((3 : ℝ) / 2) = 2 / 3 * Real.sqrt (2 / 3) := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
        Real.sqrt_eq_rpow]
    show (2 / 3 : ℝ) ^ ((3 : ℝ) / 2) * hF.r8.choose_spec.choose * Real.sqrt F.κ
      / hF.r8.choose ^ 2 = bd d
    rw [hΓ', hσ', hκ, h32, Real.sqrt_one, bd]
    field_simp
    ring
  · intro s u k
    show LaxFamily.lfFloorRHS F.κ (F.W s) (F.γ s) u (Dk k) = Kpz.floorRHS d s u k
    rw [hκ, hW s, hγ s]
    unfold LaxFamily.lfFloorRHS Kpz.floorRHS Wu gam
    ring_nf

end Kpz.LaxChain
