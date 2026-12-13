module

public import Squeezing.GraphSpinSparseRowsMatrix
public import Squeezing.GraphSpinSparseRowsRank
public import Squeezing.GraphSpinSparseThreshold

@[expose] public section

/-!
# Independent planar and axial interaction matrices
-/

noncomputable section
namespace Squeezing.GraphSpin.Sparse
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Finset
open scoped InnerProductSpace

variable {N : ℕ} {B X Z : Mat N} {C η q : ℝ}

variable {J Jz δ : ℝ}

/-- The centered spectral inequalities include symmetry and the
constant row sums. Only the absolute row concentration is shared. -/
structure Kernels (X Z : Mat N) (J Jz δ C η : ℝ) : Prop where
  planar : Upper (centered X J) (J-δ)
  axial : Upper (centered Z Jz) (J-δ)
  hollowX : ∀ i, X i i = 0
  hollowZ : ∀ i, Z i i = 0
  rows : Rows (total X Z) C η

theorem restore_rows (hn : 0 < N) (h : Upper (centered B J) q) :
    B.IsSymm ∧ ∀ i, ∑ j, B i j = J := by
  constructor
  · have hs := h.symm.add ((uniform_symm N).smul J)
    rwa [centered,sub_add_cancel] at hs
  intro i
  have hh := h.center i
  simp only [centered,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,sum_sub_distrib,
    ←mul_sum,uniform_rows hn,mul_one,sub_eq_zero] at hh
  exact hh

theorem growth_threshold (hη : 0 < η) (hq : q ≤ 1/2) :
    growth η < q ↔ 1-η < threshold q := by
  have hh := exponent_lt_iff (p:=1-η) (d:=1) (by decide) (by push_cast; linarith) hq
  simpa only [growth,angularExponent,eta,Nat.cast_one,div_one,sub_sub_cancel,mul_one] using hh

theorem growth_endpoint (hη : 0 < η) (hq : q ≤ 1/2) :
    growth η ≤ q ↔ 1-η ≤ threshold q := by
  have hh := exponent_le_iff (p:=1-η) (d:=1) (by decide) (by push_cast; linarith) hq
  simpa only [growth,angularExponent,eta,Nat.cast_one,div_one,sub_sub_cancel,mul_one] using hh

theorem truncate (hη : 0 < η) :
    0 < min η (2/5) ∧ min η (2/5) < 1/2 ∧
      (growth (min η (2/5)) = growth η ∨ growth (min η (2/5)) < 0) := by
  refine ⟨lt_min hη (by norm_num),(min_le_right _ _).trans_lt (by norm_num),?_⟩
  rcases le_total η (2/5) with h|h
  · exact Or.inl (congrArg growth (min_eq_left h))
  right
  rw [min_eq_right h,growth]
  norm_num

namespace Kernels
variable (h : Kernels X Z J Jz δ C η)
include h

theorem weaken (hc : 0 ≤ C) (hq : 0 ≤ q) (hu : q ≤ η) : Kernels X Z J Jz δ C q :=
  { h with rows := h.rows.weaken hc hq hu }

theorem norms (hc : 0 ≤ C) (hη : 0 < η) (hn : 0 < N) :
    Bounded (centered X J) (width C J Jz) ∧ Bounded (centered Z Jz) (width C J Jz) := by
  obtain ⟨ht,hu,_⟩ := truncate hη
  have hh := h.weaken hc ht.le (min_le_left _ _)
  obtain ⟨hx,hz⟩ := hh.rows.both J Jz ht.le (by linarith)
  exact ⟨hx.bounded hn h.planar,hz.bounded hn h.axial⟩

theorem diagonal (hc : 0 ≤ C) (hn : 0 < N) :
    GraphEnergy.diag (centered X J) ≤ width C J Jz ∧
    GraphEnergy.diag (centered Z Jz) ≤ width C J Jz := by
  rw [centered_diag J h.hollowX hn,centered_diag Jz h.hollowZ hn,width]
  constructor <;> linarith [abs_nonneg J,abs_nonneg Jz]

theorem size (hc : 0 < C) (hη : 0 ≤ η) (hu : η < 1/2) (hn : 0 < N) :
    cost (centered X J) (centered X J) (centered Z Jz) ≤
      sizeFactor (width C J Jz) η*(N:ℝ)^(1-2*η) := by
  obtain ⟨hx,hz⟩ := h.rows.both J Jz hη (by linarith)
  obtain ⟨hd,he⟩ := h.diagonal hc.le hn
  exact hx.cost_power hz (width_pos hc _ _).le hu hn hd he

theorem angular (hc : 0 < C) (hη : 0 ≤ η) (hu : η < 1/2) (hn : 0 < N) :
    error (centered Z Jz - centered X J)
      (cost (centered X J) (centered X J) (centered Z Jz)) ≤
      angularFactor (width C J Jz) η*(N:ℝ)^growth η := by
  obtain ⟨hx,hz⟩ := h.rows.both J Jz hη (by linarith)
  obtain ⟨hd,he⟩ := h.diagonal hc.le hn
  have hb (i) : (centered Z Jz - centered X J) i i =
      -(Jz*(N:ℝ)⁻¹) - -(J*(N:ℝ)⁻¹) := by
    rw [Matrix.sub_apply,centered_hollow Jz h.hollowZ,centered_hollow J h.hollowX]
  exact hx.difference hz (width_pos hc _ _).le hη hu
    (h.axial.symm.sub h.planar.symm) hb hn hd he

end Kernels

end Squeezing.GraphSpin.Sparse
