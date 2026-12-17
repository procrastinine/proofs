import Kpz.ThermalCurrent.FamilySize

/-!
# Uniform bounds on the rescaled ordered-pair coefficient

With rapidity Λs the dimensionless variable u²/(u²+W) stays in a
fixed compact interval in (0,1]. It enters both the leading term and
the error squared, so the error gains an additional factor 1/Λ.
-/


noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

open Filter Topology Kpz.ThermalState.Block Kpz.ThermalTransport


variable {S : Kpz.LaxFamily.Setting N d} {ι : ℕ → Type}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] {s : ℕ} (F : LaxData S ι)
    (h₁ : F.R1) (hs : 1 ≤ s) (u : ℝ)


namespace FamilySize

variable {F} {H : FamilySize F} {Λ : ℝ}


def fraction (F : LaxData S ι) (s : ℕ) (u : ℝ) := u^2 / (u^2+F.W s)

theorem Good.positive (h : H.Good s) : 0 < F.W s :=
  (mul_pos H.pos (sq_pos_of_pos h.size)).trans_le h.wl

theorem Good.fraction_le (h : H.Good s) (u : ℝ) : fraction F s u ≤ 1 := by
  have hw := h.positive
  exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right hw.le)

theorem Good.fraction_ge (h : H.Good s) (hΛ : 1 ≤ Λ) :
    1/(1+H.hi) ≤ fraction F s (Λ*s) := by
  have hH := H.hi_pos
  have hw := h.positive
  have hs := h.size
  rw [fraction,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_add,mul_one,mul_comm _ H.hi]
  exact add_le_add le_rfl (h.wu.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hs.le (le_mul_of_one_le_left hs.le hΛ) _) hH.le))

theorem Good.pair_eq (h : H.Good s) (hΛ : 1 ≤ Λ) :
    Λ^3 * s * pairFactor F s (Λ*s) =
      (F.κX^3 * S.𝔤.Cadj / 2) * ((F.aux s).cT/(s:ℝ)^2) * fraction F s (Λ*s)^2 := by
  have hs := h.size
  have hL := zero_lt_one.trans_le hΛ
  have hw := h.positive
  unfold pairFactor fraction
  field_simp

def bottom (H : FamilySize F) :=
  (|F.κX|^3 * S.𝔤.Cadj / 2) * H.lo * (1/(1+H.hi))^2

def upper (H : FamilySize F) := (|F.κX|^3 * S.𝔤.Cadj / 2) * H.hi

theorem bottom_pos (H : FamilySize F) (hp : F.κX ≠ 0) : 0 < H.bottom := by
  have hl := H.pos
  have hh := H.hi_pos
  have hc := S.𝔤.Cadj_pos
  unfold bottom
  positivity

theorem upper_pos (H : FamilySize F) (hp : F.κX ≠ 0) : 0 < H.upper := by
  have hh := H.hi_pos
  have hc := S.𝔤.Cadj_pos
  unfold upper
  positivity

theorem Good.pair (h : H.Good s) (hΛ : 1 ≤ Λ) :
    H.bottom ≤ |Λ^3 * s * pairFactor F s (Λ*s)| ∧
    |Λ^3 * s * pairFactor F s (Λ*s)| ≤ H.upper := by
  have hc := S.𝔤.Cadj_pos
  have hl := H.pos
  have hh := H.hi_pos
  have hs := h.size
  have ha := h.variance
  have hf := h.fraction_ge hΛ
  have hf' : 0 ≤ fraction F s (Λ*s) := (by positivity : 0 ≤ 1/(1+H.hi)).trans hf
  have h₁ := (le_div_iff₀ (sq_pos_of_pos hs)).mpr h.vl
  have h₂ := (div_le_iff₀ (sq_pos_of_pos hs)).mpr h.vu
  rw [h.pair_eq hΛ,abs_mul,abs_mul,abs_div,abs_mul,abs_pow,abs_of_pos hc,
    abs_of_pos (show (0:ℝ) < 2 by norm_num),abs_of_pos (div_pos ha (sq_pos_of_pos hs)),
    abs_of_nonneg (sq_nonneg (fraction F s (Λ*s)))]
  constructor
  · unfold bottom
    gcongr
  · unfold upper
    refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hf' (h.fraction_le _))).trans ?_
    gcongr

theorem Good.error_eq (h : H.Good s) (hΛ : 1 ≤ Λ) :
    Λ^4 * s * errorFactor F s (Λ*s) =
      (2 * F.κX^2 * S.𝔤.Cadj * (∑ b, ‖S.V.T b‖)) *
      (Real.sqrt ((N:ℝ) * (F.aux s).cT)/s) * (F.W s/(s:ℝ)^2) * fraction F s (Λ*s)^2 := by
  have hs := h.size
  have hL := zero_lt_one.trans_le hΛ
  have hw := h.positive
  unfold errorFactor traceFactor scatteringSize fraction
  rw [div_pow,mul_pow (2:ℝ),Real.sq_sqrt hw.le,Real.sq_sqrt (by positivity)]
  field_simp

def residual (H : FamilySize F) :=
  (2 * F.κX^2 * S.𝔤.Cadj * (∑ b, ‖S.V.T b‖)) * Real.sqrt ((N:ℝ)*H.hi) * H.hi

theorem residual_nonneg (H : FamilySize F) : 0 ≤ H.residual := by
  have hh := H.hi_pos
  have hc := S.𝔤.Cadj_pos
  unfold residual
  positivity

theorem Good.error (h : H.Good s) (hΛ : 1 ≤ Λ) :
    Λ^4 * s * errorFactor F s (Λ*s) ≤ H.residual := by
  have hc := S.𝔤.Cadj_pos
  have hh := H.hi_pos
  have hs := h.size
  have hw := h.positive
  have hf : 0 ≤ fraction F s (Λ*s) := by unfold fraction; positivity
  have h₁ := (div_le_iff₀ hs).mpr h.sqrt
  have h₂ := (div_le_iff₀ (sq_pos_of_pos hs)).mpr h.wu
  rw [h.error_eq hΛ]
  refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hf (h.fraction_le _))).trans ?_
  unfold residual
  gcongr

theorem phase_small {s k : ℝ} (hΛ : 1 ≤ Λ) (hs : Λ^2 ≤ s) (hk : |k| *(Λ*s)^2 ≤ 1) :
    Λ^4 * s * |k| ≤ 1 := by
  have hL := zero_lt_one.trans_le hΛ
  have he := (sq_pos_of_pos hL).trans_le hs
  calc
    Λ^4 * s * |k| = |k| * Λ^2 * s * Λ^2 := by ring
    _ ≤ |k| * Λ^2 * s * s := by gcongr
    _ = |k| * (Λ*s)^2 := by ring
    _ ≤ 1 := hk

end FamilySize
end Kpz.ThermalCurrent
