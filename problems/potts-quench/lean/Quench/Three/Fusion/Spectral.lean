module

public import Quench.Three.Fusion.AngleFactors
public import Quench.Potts.Homogeneous

/-!
# Operator identities for complex three-colour rows

The fusion equations hold on the configuration space, before choosing
an eigenvector. The trigonometric identities here cover both half-planes
and all positive ring lengths. The parity sign in the first drive and in
the second product comes from the trace of the auxiliary block.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Inversion

abbrev Configuration (n : ℕ) := Fin n → Colour
abbrev Operator (n : ℕ) := Matrix (Configuration n) (Configuration n) ℂ

/-- The physical transfer with the overall trigonometric factor included. -/
def hat (n : ℕ) (t : ℂ) : Operator n :=
  homogeneous Colour (finRotate n) (d (1-t)) (d t/D₃)

def Y (n : ℕ) (t : ℂ) := remainder Colour n (weight ell (-t)) (weight ell t)

def Z (n : ℕ) (t : ℂ) := Y n (t+3)

/-- The sign from a complete circuit of the auxiliary factor. -/
def parityFactor (n : ℕ) : ℂ := (-1)^n

@[simp] theorem parityFactor_sq (n : ℕ) : parityFactor n * parityFactor n = 1 := by
  rw [parityFactor, ← mul_pow, neg_mul_neg, one_mul, one_pow]

@[simp] theorem parityFactor_star (n : ℕ) : star (parityFactor n) = parityFactor n := by
  simp [parityFactor]

@[simp] theorem parityFactor_norm (n : ℕ) : ‖parityFactor n‖ = 1 := by
  simp [parityFactor]

theorem parityFactor_ne (n : ℕ) : parityFactor n ≠ 0 := by
  simp [parityFactor]

/-- The pair of shifted rows in the second fusion identity. -/
def Wpair (n : ℕ) (t : ℂ) : Operator n :=
  parityFactor n • ((normW t ^ (2*n))⁻¹ • ((hat n (1/2-t))ᵀ * hat n (t+7/2)))

variable {n : ℕ} {t : ℂ}

theorem hat_transfer_of_ne (n : ℕ) (hd : d (1-t) ≠ 0) :
    hat n t = d (1-t) ^ (2*n) • transfer Colour (finRotate n) (weight ell t) := by
  rw [hat, weight_d, homogeneous_transfer _ _ hd, Fintype.card_fin]

theorem hat_transfer (n : ℕ) (h : t.im ≠ 0) :
    hat n t = d (1-t) ^ (2*n) • transfer Colour (finRotate n) (weight ell t) :=
  hat_transfer_of_ne n (d_ne (show (1-t).im ≠ 0 by simpa using h))

theorem hat_transpose (t : ℂ) (b a : Configuration n) :
    (hat n t)ᵀ b a = hat n (1-t) (b ∘ finRotate n) a := by
  unfold hat
  rw [homogeneous_reflect _ _ _ _ _ (by simpa using D₃_sq) D₃_ne,
    sub_sub_cancel]

theorem Y_param (n : ℕ) (h : t.im ≠ 0) :
    Y n t = remainder Colour n (forward (-param t)) (forward (param t)) := by
  rw [Y, weight_forward h, weight_reverse h]

theorem Z_param (n : ℕ) (h : t.im ≠ 0) :
    Z n t = remainder Colour n (shifted (-param t)) (shifted (param t)) := by
  rw [Z, Y, weight_shifted h, weight_unshifted h]

theorem Wpair_param (n : ℕ) (h : t.im ≠ 0) :
    Wpair n (t+1/2) = parityFactor n • (factor (param t) ^ n •
      ((transfer Colour (finRotate n) (forward (-param t)))ᵀ *
        transfer Colour (finRotate n) (next (param t)))) := by
  rw [Wpair]
  congr 1
  rw [show 1/2-(t+1/2) = -t by ring, show t+1/2+7/2 = t+4 by ring,
    hat_transfer n (show (-t).im ≠ 0 by simpa using h),
    hat_transfer n (show (t+4).im ≠ 0 by simpa using h), weight_reverse h,
    weight_next h, sub_neg_eq_add, show 1-(t+4) = -(t+3) by ring, factor_param h,
    Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
  rw [← pow_mul, div_pow, mul_pow]
  congr 1
  ring

theorem first_fusion (hn : 0 < n) (h : t.im ≠ 0) :
    Y n t = (parityFactor n * Complex.tan (Real.pi * t/2) ^ (2*n)) • Z n t := by
  rw [parityFactor, Y_param n h, Z_param n h, ring_turn hn (param_p3 h) (param_m3 h)
    (param_m1 h) (param_p1 h), tangentSq_param h, pow_mul]

theorem second_fusion (hn : 0 < n) (h : t.im ≠ 0) :
    Z n (t-1/2) * Z n (t+1/2) = 1 + Wpair n t := by
  suffices H : ∀ s : ℂ, s.im ≠ 0 → Z n s * Z n (s+1) = 1 + Wpair n (s+1/2) by
    have f := H (t-1/2) (by simpa using h)
    rwa [sub_add_cancel, show t-1/2+1 = t+1/2 by ring] at f
  intro s hs
  rw [Z_param n hs, Z, Y, show s+1+3 = s+4 by ring, weight_next hs, weight_back hs,
    Wpair_param n hs, parityFactor, ring_fusion hn (param_p3 hs) (param_m3 hs)
      (param_m1 hs) (param_p1 hs)]

end Quench.Potts.Three.Spectral
end
