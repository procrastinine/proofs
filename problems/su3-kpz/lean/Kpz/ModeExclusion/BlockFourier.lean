import Kpz.ModeExclusion.BlockCount

/-!
# Exact Fourier representation of the microscopic two-block correlation
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Fibre Kpz.Setting
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ModeExclusion.Microscopic

variable {d : ℕ} [NeZero d] {q r : Matrix (Fin d) (Fin d) ℂ} {x y : ℤ} {v w : Hs d}

open Real MeasureTheory Kpz.Profile Kpz.Transport Kpz.Profile.UniformColour
open Kpz.Profile.UniformColour.Certificate Kpz.Profile.UniformColour.Certificate.Clock
open scoped ENNReal

lemma spin_entry (hn : chi q = 1) (t : ℝ) (x y : ℤ) :
    (⟪(swapBond d).U t (qv q x),qv q y⟫_ℂ).re = ct q t (y-x) := by
  rw [ct,Bond.ct,hn,div_one,← inner_conj_symm,Complex.conj_re,
    (swapBond d).inner_qv_U y,(swapBond d).inner_qv_U (y-x),Sh_qv,Sh_qv]
  ring_nf

lemma spin_sum (hn : chi q = 1) (N t i j : ℕ) :
    blockCorr q N t i j = (∑ a ∈ range (N^2), ∑ b ∈ range (N^2),
      ct q ((N:ℝ)^3*t) ((b:ℤ)-a+((j:ℤ)-i)*N^2)) / (N:ℝ)^2 := by
  rw [blockCorr,forward,blockSpin,blockSpin,map_smul,inner_smul_left,inner_smul_right]
  simp only [Complex.conj_ofReal,map_sum,sum_inner,inner_sum,
    ← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.re_ofReal_mul,Complex.re_sum,
    spin_entry hn]
  have h (a b : ℕ) : (↑(j*N^2):ℤ)+b - ((↑(i*N^2):ℤ)+a) =
      (b:ℤ)-a+((j:ℤ)-i)*N^2 := by push_cast; ring
  simp only [h]
  rw [Finset.sum_comm]
  ring

lemma block_fourier (hh : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (hn : chi q = 1)
    {N : ℕ} (hN : 0 < N) (t i j : ℕ) :
    blockCorr q N t i j =
      cosineIncrement (fun p => cos (((i:ℝ)-j)*p) *
        chargeCos q (p/(N:ℝ)^2) ((N:ℝ)^3*t)) 1 := by
  let τ := (N:ℝ)^3*t
  let z := ((j:ℤ)-i)*N^2
  have hs := separation_average (fun y => ct q τ (y+z)) (N^2) (by positivity)
  rw [Nat.cast_pow] at hs
  rw [spin_sum hn,hs,
    weighted_shift (Nonlinear.summable_response hh h0 ht τ) (ct_even τ) (N:ℝ) z]
  have he : (z:ℝ)/(N:ℝ)^2 = -((i:ℝ)-j) := by
    unfold z
    push_cast
    rw [mul_div_cancel_right₀ _ (by positivity),neg_sub]
  simp only [he,neg_mul,cos_neg]
  rfl

end Kpz.ModeExclusion.Microscopic
