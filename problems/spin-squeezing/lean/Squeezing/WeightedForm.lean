module

public import Squeezing.WeightedDouble

@[expose] public section

/-!
# Preservation of a quadratic form by the real resolvent
-/

noncomputable section
namespace Squeezing.WeightedTorque
open ChainOperators Conjecture GuardHilbert HybridGibbs Mixed MixedNoise
open GraphEnergy GraphEnergy.Thermal GraphEnergy.MeanField ProductEnergy
open Velocity Velocity.Pointer TowerIdentity
open Ward hiding ad
open scoped InnerProductSpace
variable {N : ℕ} {σ L R A B G T D : Op N} {x s t b z C K : ℝ}


variable {u v w : Space N}

theorem shift_left (ht : T.toLinearMap.IsSymmetric) (A : Op N)
    (hu : T u = (s:ℂ) • w) (hw : T w = (s:ℂ) • (v-u)) :
    s*(‖A u‖^2+‖A w‖^2) = s*(⟪A u,A v⟫_ℂ).re +
      (⟪A u,comm T A w⟫_ℂ).re - (⟪comm T A u,A w⟫_ℂ).re := by
  have he (r : Space N) : comm T A r = T (A r) - A (T r) := rfl
  rw [he,he,hu,hw,map_smul,map_smul,map_sub,inner_sub_right,inner_sub_left,inner_smul_right,
    inner_smul_left,Complex.conj_ofReal,inner_sub_right,Complex.sub_re,Complex.sub_re,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul,Complex.sub_re,norm_square,norm_square,
    show ⟪T (A u),A w⟫_ℂ = ⟪A u,T (A w)⟫_ℂ from ht _ _]
  ring

theorem one_field (ht : T.toLinearMap.IsSymmetric) (A : Op N) (hs : 0 < s)
    (hu : T u = (s:ℂ) • w) (hw : T w = (s:ℂ) • (v-u)) :
    s^2 * (‖A u‖^2+‖A w‖^2) ≤
      2*s^2 * ‖A v‖^2 + 4*(‖comm T A u‖^2+‖comm T A w‖^2) := by
  have h (x y : Space N) : |(⟪x,y⟫_ℂ).re| ≤ ‖x‖*‖y‖ :=
    (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
  have ha := mul_le_mul_of_nonneg_left (abs_le.mp (h (A u) (A v))).2 (sq_nonneg s)
  have hb := mul_le_mul_of_nonneg_left (abs_le.mp (h (A u) (comm T A w))).2 hs.le
  have hc := mul_le_mul_of_nonneg_left (abs_le.mp (h (comm T A u) (A w))).1 hs.le
  have he := congrArg (fun z => s*z) (shift_left ht A hu hw)
  linarith only [ha,hb,hc,he,sq_nonneg (s*‖A u‖ - s*‖A v‖),
    sq_nonneg (s*‖A u‖ - 2*‖comm T A w‖),sq_nonneg (s*‖A w‖ - 2*‖comm T A u‖),
    sq_nonneg (s*‖A w‖)]

variable {ι : Type*} [Fintype ι]

def form (F : ι → Op N) (u : Space N) := ‖u‖^2 + ∑ i, ‖F i u‖^2

theorem form_pos (F : ι → Op N) (v : Space N) : 0 ≤ form F v := by
  unfold form
  positivity

theorem many_fields (ht : T.toLinearMap.IsSymmetric) {F : ι → Op N}
    (hc : ∀ v, ∑ i, ‖comm T (F i) v‖^2 ≤ K^2 * form F v)
    (hs : 0 < s) (hk : 0 ≤ K) (hb : 4*K ≤ s)
    (hu : T u = (s:ℂ) • w) (hw : T w = (s:ℂ) • (v-u)) :
    form F u ≤ 4*form F v := by
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun i _ => one_field ht (F i) hs hu hw
  have hi := one_field ht 1 hs hu hw
  have h₀ : comm T 1 = 0 := by change T*1-1*T = 0;rw [one_mul,mul_one,sub_self]
  simp only [one_apply_eq_self,h₀,zero_apply,norm_zero,zero_pow (by decide : 2≠0),
    add_zero,mul_zero] at hi
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at hh
  have hx : s^2 * (form F u + form F w) ≤ 2*s^2 * form F v +
      4*K^2*(form F u + form F w) := by
    have h₁ := hc u
    have h₂ := hc w
    unfold form at *
    linarith only [hh,hi,h₁,h₂]
  have hv := add_nonneg (form_pos F u) (form_pos F w)
  have hy := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb 2) hv
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hs)
  linarith only [hx,hy,mul_nonneg (sq_nonneg s) hv,mul_nonneg (sq_nonneg s) (form_pos F w)]

end Squeezing.WeightedTorque
