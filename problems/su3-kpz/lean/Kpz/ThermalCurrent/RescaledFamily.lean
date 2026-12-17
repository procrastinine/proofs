import Kpz.ThermalCurrent.LaxWindows
import Kpz.LaxFamily.WedgeReal

/-!
# Affine changes of the physical interaction

Multiplying a bond by a nonzero real number divides the Lax
coupling by the same number. Adding a real scalar leaves it
unchanged. At zero rapidity the resulting gate differs only by a
sign, so the sector transitions and all their bounds are unchanged.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport.Auxiliary Kpz.Yangian Kpz.ThermalRegister
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent

variable {N d : ℕ} {S : Kpz.LaxFamily.Setting N d} {ι : ℕ → Type}
  [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] {F : LaxData S ι}
  {a z : ℝ} {v y : Fin N → ℝ}

namespace Affine

def model (S : Kpz.LaxFamily.Setting N d) (a z : ℝ) (ha : a ≠ 0) :
    Kpz.LaxFamily.Setting N d where
  𝔤 := S.𝔤
  V := S.V
  two_le := S.two_le
  h := (a:ℂ) • S.h + (z:ℂ) • 1
  h_herm := by
    simp only [conjTranspose_add,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
      S.h_herm,conjTranspose_one]
  h_inv := by
    intro b
    rw [Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,S.h_inv b,Matrix.one_mul,
      Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_one]
  h_swap := by
    rw [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_one,Matrix.add_mul,
      Matrix.smul_mul,Matrix.smul_mul,S.h_swap,swapM_mul_swapM]
  h_ne := by
    intro w h
    apply S.h_ne ((a:ℂ)⁻¹ * (w-z))
    rw [mul_smul,sub_smul,← eq_sub_of_add_eq h,inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr ha)]

def data (F : LaxData S ι) (a z : ℝ) (ha : a ≠ 0) : LaxData (model S a z ha) ι where
  aux := F.aux
  κX := a⁻¹ * F.κX
  c s := a⁻¹ * F.c s
  W s := (a⁻¹)^2 * F.W s

variable (F) (a z) (ha : a ≠ 0)

theorem scaled (s : ℕ) : (data F a z ha).Z s = ((a⁻¹:ℝ):ℂ) • F.Z s := by
  simp only [LaxData.Z,data,Complex.ofReal_mul,smul_add,smul_smul]
  rfl

theorem square (h : F.R1) : (data F a z ha).R1 := by
  intro s hs
  obtain ⟨hp,he⟩ := h s hs
  constructor
  · change 0 < (a⁻¹)^2 * F.W s
    exact mul_pos (sq_pos_of_ne_zero (inv_ne_zero ha)) hp
  rw [scaled,Matrix.smul_mul,Matrix.mul_smul,he,smul_smul,smul_smul]
  simp only [data,Complex.ofReal_mul,sq]

theorem exchange (h : F.R3) : (data F a z ha).R3 := by
  intro s t hs ht
  obtain ⟨U,hu,he⟩ := h s t hs ht
  refine ⟨U,hu,?_⟩
  rw [scaled,scaled,emb13_smul,emb23_smul]
  simp only [Matrix.smul_mul,Matrix.mul_smul,he]

theorem vertex (s : ℕ) :
    (data F a z ha).R s 0 = ((a⁻¹ / |a⁻¹|:ℝ):ℂ) • F.R s 0 := by
  simp only [LaxData.R,LaxData.L,scaled,zero_pow (by decide : 2 ≠ 0),zero_add,
    Complex.ofReal_zero,zero_smul,smul_smul]
  rw [show (data F a z ha).W s = (a⁻¹)^2 * F.W s from rfl,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]
  simp only [Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_div]
  congr 1
  rw [_root_.mul_inv_rev]
  ring

theorem transitions (s : ℕ) (P Q : Module.End ℂ (Matrix (ι s) (ι s) ℂ)) :
    LaxData.pjl ((data F a z ha).R s 0) P Q = LaxData.pjl (F.R s 0) P Q := by
  rw [vertex]
  rcases lt_or_gt_of_ne (inv_ne_zero ha) with h|h
  · rw [abs_of_neg h,div_neg_eq_neg_div,div_self h.ne,Complex.ofReal_neg,Complex.ofReal_one,
      neg_smul,one_smul]
    simp only [LaxData.pjl,conjTranspose_neg,Matrix.neg_mul,Matrix.mul_neg,neg_neg]
  · rw [abs_of_pos h,div_self h.ne',Complex.ofReal_one,one_smul]

theorem absorption (h : F.R5) : (data F a z ha).R5 := by
  obtain ⟨D,C,h⟩ := h
  refine ⟨D,C,fun s hs => ?_⟩
  obtain ⟨Sec,B,m,hz,hm,hg,hb⟩ := h s hs
  refine ⟨Sec,⟨B.D,B.zero,B.mono,B.exhaust,B.inv,B.mulL,B.mulR,B.cas⟩,m,hz,hm,?_,hb⟩
  simp only [transitions]
  exact hg

theorem growth (h : F.R8) : (data F a z ha).R8 := by
  obtain ⟨σ,Γ,C,hσ,hΓ,he⟩ := h
  refine ⟨|a⁻¹| * σ,Γ,max ((a⁻¹)^2*C) C,mul_pos (abs_pos.mpr (inv_ne_zero ha)) hσ,
    hΓ,fun s hs => ?_⟩
  obtain ⟨hw,hg⟩ := he s hs
  constructor
  · change |(a⁻¹)^2*F.W s - (|a⁻¹| * σ)^2 * (s:ℝ)^2| ≤ _
    rw [mul_pow,sq_abs,mul_assoc,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
    refine (mul_le_mul_of_nonneg_left hw (sq_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
  exact hg.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))


theorem reality (h : F.R6 y) : (data F a z ha).R6 y := by
  obtain ⟨u,hu,r,H,hh,hdiag,hsep,hy,hvs⟩ := h
  refine ⟨u,hu,r,H,?_,hdiag,hsep,hy,?_⟩
  · have he : (u ⊗ₖ u) * (u ⊗ₖ u)ᴴ = 1 := by
      rw [conjTranspose_kronecker,← mul_kronecker_mul,hu,one_kronecker_one]
    intro i j
    change (((u ⊗ₖ u) * ((a:ℂ) • S.h + (z:ℂ) • 1) * (u ⊗ₖ u)ᴴ) i j).im = 0
    rw [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_one,Matrix.add_mul,
      Matrix.smul_mul,Matrix.smul_mul,he,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply]
    by_cases h : i = j <;> simp [smul_eq_mul,hh,Matrix.one_apply,h]
  intro s hs
  obtain ⟨V,hv,hv',ht⟩ := hvs s hs
  refine ⟨V,hv,hv',?_⟩
  rw [scaled,map_star_smul',show star (((a⁻¹:ℝ):ℂ)) = _ from Complex.conj_ofReal _,Matrix.mul_smul,
    Matrix.smul_mul,ht]

theorem sectors (p : ℕ) (s : ℕ) (h : RatioCriterion (F.aux s) (((s:ℝ)+1)^p)) :
    RatioCriterion ((data F a z ha).aux s) (((s:ℝ)+1)^p) := by
  obtain ⟨Sec,D,hi,hb⟩ := h
  exact ⟨Sec,⟨D.eigen,D.D,D.cas,D.edge⟩,hi,hb⟩

end Affine

/-- Affine changes preserve the thermal family even for negative
slopes, which reverse the sign of its coupling. -/
theorem ThermalFamily.rescale (h : ThermalFamily F) (a z : ℝ) (ha : a ≠ 0) :
    ThermalFamily (Affine.data F a z ha) := by
  obtain ⟨w,hw,hr⟩ := h.reality
  obtain ⟨p,hp,hs⟩ := h.sectors
  exact ⟨mul_ne_zero (inv_ne_zero ha) h.coupling,Affine.square F a z ha h.square,
    Affine.exchange F a z ha h.exchange,Affine.absorption F a z ha h.absorption,
    ⟨w,hw,Affine.reality F a z ha hr⟩,Affine.growth F a z ha h.growth,
    ⟨p,hp,fun s h => Affine.sectors F a z ha p s (hs s h)⟩⟩

end Kpz.ThermalCurrent
