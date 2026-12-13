import Kpz.Profile.ScatterOpticalRectangle

/-!
# Summing an even geometric correlation away from the origin

The two tails of the sequence give a rational function of the
momentum. A first difference supplies one factor of the momentum,
and a second difference gives the squared lattice dispersion.
-/

noncomputable section

open Matrix Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Optical

def rowPhase (k : ℝ) := Complex.exp (-(k:ℂ)*Complex.I)

lemma rowPhase_norm (k : ℝ) : ‖rowPhase k‖ = 1 := norm_z k

lemma rowPhase_ne (k : ℝ) : rowPhase k ≠ 0 := Complex.exp_ne_zero _

lemma rowPhase_ck (k : ℝ) : ck k = rowPhase k - 1 := by
  unfold ck Setting.ph rowPhase
  congr 2
  push_cast
  ring

lemma rowPhase_product (k : ℝ) :
    (rowPhase k - 1) * conj (rowPhase k - 1) = ((Dk k ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj',show ‖rowPhase k-1‖ = Dk k from norm_z_sub_one k]
  push_cast
  rfl

/-- Real part of the one-sided geometric sum. -/
def rowKernel (W k : ℝ) :=
  (W - W^2 * Dk k^2 / 2) / (1+W*(W-1)*Dk k^2)

lemma rowKernel_eq {W : ℝ} (hw : 1 ≤ W) (k : ℝ) :
    (rowPhase k / (1-((1-1/W:ℝ):ℂ)*rowPhase k)).re = rowKernel W k := by
  have hp : 0 < W := by linarith
  have hl : 0 ≤ W-1 := by linarith
  have hne : 0 < 1 + W*(W-1)*Dk k^2 := by positivity
  have h₁ (a : ℝ) : (rowPhase k / (1-(a:ℂ)*rowPhase k)).re =
      (Real.cos k - a) / ((1-a)^2 + a*Dk k^2) := by
    rw [Complex.div_re,← Complex.sq_norm,rowPhase,norm_one_sub_sq]
    rw [z_eq]
    simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
      Complex.one_re,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
    linear_combination -(a / ((1-a)^2 + a*Dk k^2)) * Real.sin_sq_add_cos_sq k
  rw [h₁,rowKernel,show Real.cos k = 1-Dk k^2/2 by rw [Kpz.Dk_sq];ring]
  have hd : (1-(1-1/W))^2 + (1-1/W)*Dk k^2 = (1+W*(W-1)*Dk k^2)/W^2 := by
    field_simp
    ring
  rw [hd]
  field_simp
  ring

variable {f : ℤ → ℂ} {k : ℝ} {b : ℂ}

lemma two_tails {W A : ℝ} (hw : 1 ≤ W)
    (hp : ∀ m : ℕ, f ((m:ℤ)+1) = ((1-1/W:ℝ):ℂ)^m * (A:ℂ))
    (hn : ∀ m : ℕ, f (-((m:ℤ)+1)) = ((1-1/W:ℝ):ℂ)^m * (A:ℂ)) (k : ℝ) :
    HasSum (fun m : ℤ => rowPhase k ^ m * f m) (f 0 + ((2*A*rowKernel W k:ℝ):ℂ)) := by
  let z := rowPhase k
  let l : ℂ := ((1-1/W:ℝ):ℂ)
  have hz : ‖z‖ = 1 := rowPhase_norm _
  have hl : ‖l‖ < 1 := by
    unfold l
    have hw' := zero_lt_one.trans_le hw
    rw [Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ hw hw'.le))]
    exact sub_lt_self _ (by positivity)
  have hg (w : ℂ) (hnw : ‖w‖ = 1) :
      HasSum (fun m : ℕ => w^(m+1) * (l^m * (A:ℂ))) ((A:ℂ) * (w / (1-l*w))) := by
    have he := hasSum_geometric_of_norm_lt_one (show ‖l*w‖ < 1 by rw [norm_mul,hnw,mul_one];exact hl)
    convert he.mul_left (A*w) using 1
    · funext m
      rw [mul_pow]
      ring
    · ring
  have hnat : HasSum (fun m : ℕ => z^(m:ℤ) * f m) (f 0 + A * (z/(1-l*z))) := by
    rw [←hasSum_nat_add_iff' 1]
    rw [Finset.sum_range_one,Nat.cast_zero,zpow_zero,one_mul,add_sub_cancel_left]
    convert hg z hz using 1
    funext m
    rw [zpow_natCast,Nat.cast_add,Nat.cast_one,hp]
  have hneg : HasSum (fun m : ℕ => z^(-((m:ℤ)+1)) * f (-((m:ℤ)+1)))
      ((A:ℂ) * (conj z/(1-l*conj z))) := by
    convert hg (conj z) (by rw [Complex.norm_conj,hz]) using 1
    funext m
    rw [hn,_root_.zpow_neg,← Complex.inv_eq_conj hz,← _root_.inv_zpow,
      ← Nat.cast_one (R := ℤ),← Nat.cast_add,zpow_natCast]
  convert HasSum.of_nat_of_neg_add_one (f := fun m : ℤ => z^m * f m) hnat hneg using 1
  symm
  have h : conj (z/(1-l*z)) = conj z/(1-l*conj z) := by
    simp only [l,map_div₀,map_sub,map_one,map_mul,Complex.conj_ofReal]
  rw [←h,←rowKernel_eq hw,Complex.ofReal_mul,Complex.re_eq_add_conj]
  change f 0 + _ + _ = f 0 + ((2*A:ℝ):ℂ) * ((z/(1-l*z)+conj (z/(1-l*z)))/2)
  push_cast
  ring

lemma first_difference (h : HasSum (fun m : ℤ => rowPhase k ^ m * f m) b) :
    HasSum (fun m : ℤ => rowPhase k ^ m * (f (m-1)-f m)) ((rowPhase k-1)*b) := by
  have h' := ((Equiv.subRight (1:ℤ)).hasSum_iff.mpr h).mul_left (rowPhase k)
  convert h'.sub h using 1
  · funext m
    simp only [Function.comp_apply,Equiv.subRight_apply]
    rw [←mul_assoc,show rowPhase k * rowPhase k^(m-1) = rowPhase k^m by
      rw [mul_comm,←zpow_add_one₀ (rowPhase_ne k),sub_add_cancel]]
    ring
  · ring

lemma second_difference (h : HasSum (fun m : ℤ => rowPhase k ^ m * f m) b) :
    HasSum (fun m : ℤ => rowPhase k ^ m * ((f m-f (m+1))-(f (m-1)-f m)))
      (((Dk k ^ 2:ℝ):ℂ)*b) := by
  have hg := first_difference h
  have h' := ((Equiv.addRight (1:ℤ)).hasSum_iff.mpr hg).mul_left (rowPhase k)⁻¹
  convert h'.sub hg using 1
  · funext m
    simp only [Function.comp_apply,show Equiv.addRight (1:ℤ) m = m + 1 from rfl,add_sub_cancel_right]
    rw [←mul_assoc,zpow_add_one₀ (rowPhase_ne k),mul_comm (rowPhase k^m) (rowPhase k),
      ←mul_assoc,inv_mul_cancel₀ (rowPhase_ne k)]
    ring
  · rw [←rowPhase_product,map_sub,map_one,←Complex.inv_eq_conj (rowPhase_norm k)]
    ring

end Kpz.Profile.Optical
