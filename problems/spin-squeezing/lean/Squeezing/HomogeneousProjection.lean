module

public import Squeezing.HomogeneousStability

@[expose] public section

/-!
# Correcting a detector after a small change in state

To make the detector perpendicular to the new mean, change its
component along the preparation direction. The correction is linear
in the distance between the states. We keep the squared length of
the corrected detector in the denominator until the last step.
-/

noncomputable section
namespace Squeezing.Homogeneous.Stability

open ChainOperators Conjecture Mixed GuardHilbert Direction
open scoped InnerProductSpace

variable {N : ℕ} {ψ φ : Space N} {δ a : ℝ} {v : Direction.Vector}

def shift (v : Direction.Vector) (a : ℝ) : Direction.Vector := (v.1-a,v.2.1,v.2.2)

theorem shift_pair (v : Direction.Vector) (a : ℝ) (ψ : Space N) :
    pairing (shift v a) (signal (Mixed.projector ψ)) =
      expval (observable N v) ψ - a * expval (jx N) ψ := by
  rw [combination]
  simp only [shift,pairing,signal,moment]
  ring

theorem shift_distance (v : Direction.Vector) (a : ℝ) (N : ℕ) :
    ‖observable N v-observable N (shift v a)‖ ≤ |a| * N/2 := by
  rw [observable,observable,shift]
  dsimp only
  have hs : ((v.1:ℂ) - (a:ℂ)) • jx N = (v.1:ℂ) • jx N - (a:ℂ) • jx N := by
    apply ContinuousLinearMap.ext
    intro w
    rw [sub_apply,smul_apply,smul_apply,smul_apply,sub_smul]
  rw [Complex.ofReal_sub,hs,show (v.1:ℂ) • jx N + transverse N v.2.1 v.2.2 -
      ((v.1:ℂ) • jx N - (a:ℂ) • jx N + transverse N v.2.1 v.2.2) = (a:ℂ) • jx N by abel,
    norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (jx_norm N) (abs_nonneg _)

theorem shift_length (hv : v ∈ sphere) (h : |a| ≤ 12*δ) (hd : δ ≤ 1/72) :
    |square (shift v a)-1| ≤ 36*δ := by
  have hh : square (shift v a)-1 = a*(a-2*v.1) := by
    rw [←show square v = 1 from hv]
    simp only [square_eq,shift]
    ring
  have he : |a-2*v.1| ≤ 3 := (abs_sub _ _).trans (by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [(coordinates hv).1,h,hd])
  rw [hh,abs_mul]
  exact (mul_le_mul h he (abs_nonneg _) ((abs_nonneg _).trans h)).trans_eq (by ring)

theorem adjust (h : Bright ψ) (k : Bright φ) (hd : ‖ψ-φ‖ ≤ δ) (he : δ ≤ 1/72)
    (hv : v ∈ sphere) (ho : pairing v (signal (Mixed.projector ψ)) = 0) :
    ∃ w : Direction.Vector, pairing w (signal (Mixed.projector φ)) = 0 ∧
      |square w-1| ≤ 36*δ ∧ ‖observable N v-observable N w‖ ≤ 6*δ*N ∧
      ‖observable N w‖ ≤ 2*N := by
  let a := expval (observable N v) φ / expval (jx N) φ
  have hm := norm_observable N hv
  have hx := expval_stability (observable N v) φ ψ k.unit h.unit
  rw [combination ψ,ho,zero_sub,abs_neg] at hx
  have hu : 0 ≤ δ := (norm_nonneg _).trans hd
  have ha : |a| ≤ 12*δ := by
    rw [show a = _ from rfl,abs_div,abs_of_pos k.x_pos,div_le_iff₀ k.x_pos]
    apply hx.trans
    calc
      _ ≤ 2*(3*N/2)*δ := by gcongr
      _ = 12*δ*((N:ℝ)/4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left k.mean (by positivity)
  have hr : ‖observable N v-observable N (shift v a)‖ ≤ 6*δ*N := by
    apply (shift_distance _ _ _).trans
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg N))
      (by norm_num : 0 ≤ (2:ℝ))).trans_eq (by ring)
  refine ⟨shift v a,?_,shift_length hv ha he,hr,?_⟩
  · rw [shift_pair,div_mul_cancel₀ _ k.x_pos.ne',sub_self]
  have hb := norm_le_norm_sub_add (observable N (shift v a)) (observable N v)
  rw [norm_sub_rev] at hb
  apply hb.trans
  apply (add_le_add hr hm).trans
  linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg N),show 0 ≤ (N:ℝ) from Nat.cast_nonneg N]

def ratio (ψ : Space N) (v : Direction.Vector) :=
  expval (observable N v^2) ψ / (square v * weight ψ)

theorem scale_observable (N : ℕ) (a : ℝ) (v : Direction.Vector) :
    observable N (a • v) = (a:ℂ) • observable N v := by
  rw [observable,observable,HybridCasimir.transverse_split,
    HybridCasimir.transverse_split N v.2.1 v.2.2]
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Complex.ofReal_mul,smul_add,smul_smul]

theorem scale_second (ψ : Space N) (v : Direction.Vector) (a : ℝ) :
    expval (observable N (a • v)^2) ψ = a^2 * expval (observable N v^2) ψ := by
  rw [scale_observable,sq,GibbsSymmetry.scalar_mul,GibbsSymmetry.mul_scalar,smul_smul,←sq,←Complex.ofReal_pow]
  change (⟪ψ,((a^2:ℝ):ℂ) • (observable N v * observable N v) ψ⟫_ℂ).re = _
  rw [inner_smul_right,Complex.re_ofReal_mul]
  rfl

theorem raw_orthogonal (ho : pairing v (signal (Mixed.projector ψ)) = 0) :
    raw (Mixed.projector ψ) v = (N:ℝ)*expval (observable N v^2) ψ := by
  rw [raw,Mixed.noise,moment,moment,combination,ho]
  ring

theorem Bright.cost_le_ratio (h : Bright ψ) (hv : 0 < square v)
    (ho : pairing v (signal (Mixed.projector ψ)) = 0) :
    cost (Mixed.projector ψ) ≤ (N:ℝ)*ratio ψ v := by
  have hw : pairing (Direction.normalize v) (signal (Mixed.projector ψ)) = 0 := by
    rw [Direction.normalize,pairing_left,ho,mul_zero]
  refine cost_le (witness_iff.mpr ⟨h.pos,Direction.normalize v,normalized hv,hw,le_of_eq ?_⟩)
  rw [raw_orthogonal hw,Direction.normalize,scale_second,inv_pow,Real.sq_sqrt hv.le]
  change _ = (N:ℝ)*ratio ψ v * weight ψ
  have hp := h.pos
  unfold ratio
  field_simp

theorem Bright.minimizer (h : Bright ψ) :
    ∃ v ∈ sphere, pairing v (signal (Mixed.projector ψ)) = 0 ∧
      cost (Mixed.projector ψ) = (N:ℝ)*ratio ψ v := by
  obtain ⟨_,v,hv,ho,hr⟩ := witness_iff.mp (attained (ρ:=Mixed.projector ψ) h.pos)
  change square v = 1 at hv
  refine ⟨v,hv,ho,le_antisymm (h.cost_le_ratio (by rw [hv]; exact zero_lt_one) ho) ?_⟩
  rw [ratio,hv,one_mul,←mul_div_assoc,div_le_iff₀ h.pos]
  rw [raw_orthogonal ho] at hr
  exact hr

end Squeezing.Homogeneous.Stability
