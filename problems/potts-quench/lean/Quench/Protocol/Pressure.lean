module

public import Quench.Protocol.Angles

/-!
# Pressure growth and the entropy estimate for a reading

Choosing the tilt to make successive order bounds geometric gives
the conjugate exponent for pressure. Optimizing the scalar variational
inequality recovers the original exponent for expectations, with
linear dependence on the source norm.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

variable {ι α : Type*} [Fintype α] {W : ι → Marks α}
    {b C t R D K : ℝ} {c : Profile α} {M : Marks α}

def tiltRate (b t : ℝ) := 1 + (2*t)^((1-b)⁻¹)

theorem tiltRate_pos (b : ℝ) (ht : 0 ≤ t) : 0 < tiltRate b t := by
  unfold tiltRate
  positivity

theorem tiltRate_small (hb : b < 1) (ht : 0 ≤ t) :
    t * (tiltRate b t) ^ (b-1) ≤ 1/2 := by
  have hp := tiltRate_pos b ht
  have hs := sub_pos.mpr hb
  have hh : 2*t ≤ (tiltRate b t) ^ (1-b) := by
    rw [← Real.rpow_inv_le_iff_of_pos (by positivity : 0 ≤ 2*t) hp.le hs]
    exact le_add_of_nonneg_left zero_le_one
  rw [show b-1=-(1-b) by ring,Real.rpow_neg hp.le,← div_eq_mul_inv,
    div_le_iff₀ (Real.rpow_pos_of_pos hp _)]
  linarith

theorem AngleBound.entire (h : AngleBound W C b) (hm : Controlled M R) (i : ι) :
    ‖pairing (W i) M‖ ≤ 2 * Real.exp (tiltRate b (C * normalizer b * Fintype.card α * R)) := by
  let t := C * normalizer b * Fintype.card α * R
  have hc := h.constant
  have hn := normalizer_pos h.threshold
  have hr := hm.nonneg
  have ht : 0 ≤ t := by unfold t; positivity
  have hp := tiltRate_pos b ht
  have hs := tiltRate_small (h.threshold.trans (by norm_num)) ht
  have hg := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hu (n : ℕ) : ‖orderTerm (W i) M n‖ ≤ Real.exp (tiltRate b t) * (1/2:ℝ) ^ n :=
    (h.tilt hp hm i n).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hs n) (Real.exp_pos _).le)
  apply (norm_tsum_le_tsum_norm (h.dominated.summable hm i).norm).trans
  apply ((h.dominated.summable hm i).norm.tsum_le_tsum hu (hg.mul_left _)).trans
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  dsimp [t]
  ring_nf
  exact le_rfl

theorem AngleBound.pressure (h : AngleBound W C b) (hc : BoundedField c R) (i : ι)
    {p : ℝ} (hp : 0 < p) (he : (p:ℂ) = partition (W i) c) :
    Real.log p ≤ 2 + (2 * (C * normalizer b * Fintype.card α * R)) ^ ((1-b)⁻¹) := by
  have hu := h.entire hc.controlled i
  change ‖partition (W i) c‖ ≤ _ at hu
  rw [← he,Complex.norm_of_nonneg hp.le] at hu
  apply (Real.log_le_log hp hu).trans
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp,tiltRate]
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem variational_reading {x : ℝ} (hd : 0 ≤ D) (hk : 0 ≤ K) (hb : b < 1)
    (h : ∀ s : ℝ, 0 < s → s*x ≤ D + 2 + (K*s)^((1-b)⁻¹)) :
    x ≤ 4*K*(1+D)^b := by
  have hu : 0 < 1 + D := by positivity
  have ht := sub_pos.mpr hb
  rcases hk.eq_or_lt with h0|h0
  · subst K
    simp only [mul_zero,zero_mul] at h ⊢
    by_contra! hx
    have hf := h ((D+3)/x) (by positivity)
    rw [div_mul_cancel₀ _ hx.ne',Real.zero_rpow (inv_pos.mpr ht).ne'] at hf
    linarith
  let s := (1+D)^(1-b) / K
  have hs : 0 < s := by unfold s; positivity
  have hh := h s hs
  rw [show K*s=(1+D)^(1-b) by unfold s; field,
    Real.rpow_rpow_inv hu.le ht.ne'] at hh
  have he : s * (4*K*(1+D)^b) = 4*(1+D) := by
    unfold s
    calc
      _ = 4 * ((1+D)^(1-b) * (1+D)^b) := by field
      _ = _ := by rw [← Real.rpow_add hu,sub_add_cancel,Real.rpow_one]
  apply (mul_le_mul_iff_right₀ hs).mp
  rw [he]
  linarith

theorem AngleBound.reading (h : AngleBound W C b) (hr : 0 ≤ R) (i : ι)
    {x : ℝ} (hd : 0 ≤ D) (hv : ∀ s : ℝ, 0 < s → ∃ c : Profile α,
      BoundedField c (s*R) ∧ ∃ p : ℝ, 0 < p ∧ (p:ℂ) = partition (W i) c ∧
        s*|x| ≤ D + Real.log p) :
    |x| ≤ 4 * (2 * (C * normalizer b * Fintype.card α * R)) * (1+D)^b := by
  have hc := h.constant
  have hn := normalizer_pos h.threshold
  apply variational_reading hd (by positivity) (h.threshold.trans (by norm_num))
  intro s hs
  obtain ⟨c,hc',p,hp,he,hb⟩ := hv s hs
  apply hb.trans
  rw [show 2*(C*normalizer b*Fintype.card α*R)*s =
    2*(C*normalizer b*Fintype.card α*(s*R)) by ring]
  linarith [h.pressure hc' i hp he]

end Quench.Protocol
end
