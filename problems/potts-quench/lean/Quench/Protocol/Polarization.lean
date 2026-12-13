module

public import Quench.Protocol.Probe
public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Coherent combinations and small changes of state

A diagonal estimate of degree strictly greater than one on coherent
combinations controls mixed readings with one small vector. The proof
uses a different polarization radius at each displacement. If the
degree is twice one minus the moment exponent, the positive power of
the displacement is one minus twice that exponent.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T : H →ₗ[ℂ] H} {x d : H} {q C K : ℝ}

def Coherent (T : H →ₗ[ℂ] H) (x d : H) (C q : ℝ) :=
  ∀ z : ℂ, ‖z‖ ≤ 2 →
    ‖⟪T (d + z • x), d + z • x⟫_ℂ‖ ≤ C * ‖d + z • x‖ ^ (q+1)

theorem Coherent.scaled (h : Coherent T x d C q) (hc : 0 ≤ C) (hq : 0 < q)
    (hx : ‖x‖ ≤ 1) (hd : ‖d‖ ≤ 2) {z : ℂ} (hz : ‖z‖ = ‖d‖) :
    ‖⟪T (d + z • x), d + z • x⟫_ℂ‖ ≤ C * (2*‖d‖) ^ (q+1) := by
  apply (h z (hz.trans_le hd)).trans
  apply mul_le_mul_of_nonneg_left _ hc
  apply Real.rpow_le_rpow (norm_nonneg _) _ (by positivity)
  apply (norm_add_le _ _).trans
  rw [norm_smul,hz,two_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_right (norm_nonneg _) hx)

theorem coherent_four {a b c d : ℂ} (ha : ‖a‖ ≤ K) (hb : ‖b‖ ≤ K)
    (hc : ‖c‖ ≤ K) (hd : ‖d‖ ≤ K) : ‖(a-b-I*c+I*d)/4‖ ≤ K := by
  rw [norm_div,show ‖(4:ℂ)‖ = 4 by norm_num]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<4)).mpr
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_I,one_mul]
  have h₁ := norm_sub_le a b
  have h₂ := norm_sub_le (a-b) (I*c)
  rw [norm_mul,norm_I,one_mul] at h₂
  linarith

theorem Coherent.cross (h : Coherent T x d C q) (hc : 0 ≤ C) (hq : 0 < q)
    (hx : ‖x‖ ≤ 1) (hd : ‖d‖ ≤ 2) :
    ‖⟪x,T d⟫_ℂ‖ ≤ C * 2 ^ (q+1) * ‖d‖ ^ q := by
  by_cases h0 : d = 0
  · simp [h0,Real.zero_rpow hq.ne']
  have hp := norm_pos_iff.mpr h0
  let z := (‖d‖ : ℂ)
  have hz : ‖z‖ = ‖d‖ := Complex.norm_of_nonneg hp.le
  have hb : ‖⟪T d,z • x⟫_ℂ‖ ≤ C * (2*‖d‖) ^ (q+1) := by
    rw [inner_map_polarization',sub_eq_add_neg d (z • x),
      sub_eq_add_neg d (I • z • x),← neg_smul,smul_smul,← neg_smul]
    exact coherent_four (h.scaled hc hq hx hd hz)
      (h.scaled hc hq hx hd (by simp [hz]))
      (h.scaled hc hq hx hd (by simp [hz]))
      (h.scaled hc hq hx hd (by simp [hz]))
  rw [inner_smul_right,norm_mul,hz,norm_inner_symm,Real.mul_rpow (by norm_num) hp.le,
    Real.rpow_add hp q 1,Real.rpow_one] at hb
  exact (mul_le_mul_iff_right₀ hp).mp (hb.trans_eq (by ring))

theorem Coherent.increment (h : Coherent T x d C q) (hc : 0 ≤ C) (hq : 0 < q)
    (hx : ‖x‖ ≤ 1) (hd : ‖d‖ ≤ 2) (hk : 0 ≤ K) {s : ℝ} (hs : 0 ≤ s)
    (hb : ‖d‖ ≤ K * Real.sqrt s) :
    ‖⟪x,T (x+d)⟫_ℂ - ⟪x,T x⟫_ℂ‖ ≤ C * 2 ^ (q+1) * K ^ q * s ^ (q/2) := by
  rw [map_add,inner_add_right,add_sub_cancel_left,Real.rpow_div_two_eq_sqrt q hs,mul_assoc,
    ← Real.mul_rpow hk (Real.sqrt_nonneg s)]
  exact (h.cross hc hq hx hd).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) hb hq.le) (by positivity))

end Quench.Protocol
end
