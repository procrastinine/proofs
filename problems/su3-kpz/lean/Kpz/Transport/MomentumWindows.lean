import Kpz.Transport.MomentumSpectral

/-! Spectral constant-level windows under a uniform current endpoint and clipped lower bound. -/
noncomputable section
open Matrix Real MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Kpz.Transport

open Kpz.Rows Kpz.Setting Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

theorem spectral_window_of_clipped {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ univ = 2)
    {c C h : ℝ} (hc : 0 < c) (hcC : c ≤ C) (hh : 0 < h)
    (hcut : h < (c/(6*exp 1))^3)
    (hlow : c/h^((1:ℝ)/3) ≤ clippedCurrent μ h)
    (hend : ∀ v, 0 < v → v ≤ exp (-1) →
      psi μ v ≤ C*v^((2:ℝ)/3)*exp (C*Phi (log (1/v)))) :
    ∃ v ∈ Icc h (h*((18*C/c)*exp (C*Phi (log (1/h))))^3), c/6*v^((2:ℝ)/3) ≤ psi μ v := by
  let x := h^((1:ℝ)/3)
  let E := exp (C*Phi (log (1/h)))
  let m := 18*C/c * E
  let b := h*m^3
  have hC := hc.trans_le hcC
  have hx : 0 < x := Real.rpow_pos_of_pos hh _
  have hx3 : x^3 = h := by dsimp [x]; rw [← Real.rpow_mul_natCast hh.le]; norm_num
  have hxcut : x < c/(6*exp 1) := by
    apply (pow_lt_pow_iff_left₀ hx.le (by positivity) (n:=3) (by decide)).mp
    simpa only [hx3] using hcut
  have hE : 1 ≤ E := Real.one_le_exp (mul_nonneg hC.le (Phi_nonneg _))
  have hEp := zero_lt_one.trans_le hE
  have hm : 1 ≤ m := by
    have H : 1 ≤ 18*C/c := (le_div_iff₀ hc).mpr (by linarith)
    simpa using mul_le_mul H hE zero_le_one (zero_le_one.trans H)
  have hm0 := zero_lt_one.trans_le hm
  have hb : h ≤ b := by
    have H := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one hm 3) hh.le
    simpa only [one_pow, mul_one] using H
  have hb0 := hh.trans_le hb
  have hbr : b^((1:ℝ)/3) = x*m := by
    dsimp [b,x]; rw [Real.mul_rpow hh.le (by positivity), ← Real.rpow_natCast_mul hm0.le]; norm_num
  by_contra! hn
  have H := clipped_slice_le μ hh hb (by positivity : 0 ≤ c/6)
    (fun v hv => (hn v ⟨hv.1.le,hv.2⟩).le)
  have htail : clippedCurrent μ b ≤ c/(6*x)+2*exp 1 := by
    by_cases hbe : b ≤ exp (-1)
    · have HE (v : ℝ) (hv : v ∈ Ioc b (exp (-1))) : psi μ v ≤ (C*E)*v^((2:ℝ)/3) := by
        have hv0 := hb0.trans hv.1
        have hlog0 : 0 ≤ log (1/v) := Real.log_nonneg
          ((le_div_iff₀ hv0).mpr (by linarith [hv.2, show exp (-1) ≤ 1 from Real.exp_le_one_iff.mpr (by norm_num)]))
        have hl : log (1/v) ≤ log (1/h) := Real.log_le_log (by positivity)
          (one_div_le_one_div_of_le hh (hb.trans hv.1.le))
        have he : exp (C*Phi (log (1/v))) ≤ E := Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (Phi_mono hlog0 hl) hC.le)
        exact (hend v hv0 hv.2).trans (by
          calc C*v^((2:ℝ)/3)*exp (C*Phi (log (1/v))) ≤ C*v^((2:ℝ)/3)*E :=
                 mul_le_mul_of_nonneg_left he (by positivity)
               _ = _ := by ring)
      have H' := clipped_slice_le μ hb0 hbe (mul_nonneg hC.le hEp.le) HE
      have htop := clipped_total_le μ hμ (exp_pos (-1))
      rw [Real.exp_neg, div_inv_eq_mul] at htop
      have heq : 3*(C*E)/b^((1:ℝ)/3) = c/(6*x) := by
        rw [hbr]; dsimp [m]; field_simp; ring
      rw [heq, Real.exp_neg] at H'; linarith
    · have H' := clipped_total_le μ hμ hb0
      have H'' := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (exp_pos (-1)) (le_of_not_ge hbe)
      rw [Real.exp_neg, div_inv_eq_mul] at H''
      linarith [H'.trans H'', show 0 ≤ c/(6*x) by positivity]
  change c/x ≤ _ at hlow
  change _ ≤ 3*(c/6)/x + clippedCurrent μ b at H
  have HH : c/x ≤ 3*(c/6)/x + (c/(6*x)+2*exp 1) := hlow.trans (H.trans (add_le_add_right htail _))
  field_simp at HH hxcut
  nlinarith

/-- Spectral weight of constant order in every subpolynomial window at zero momentum. -/
theorem momentum_spectral_windows (hd : 2 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ q : Matrix (Fin d) (Fin d) ℂ, qᴴ = q → q ≠ 0 → trace q = 0 →
    ∀ h : ℝ, 0 < h → h < (csharp d/(6*exp 1))^3 →
      ∃ v ∈ Icc h (h*((18*C/csharp d)*exp (C*Phi (log (1/h))))^3),
        csharp d/6*v^((2:ℝ)/3) ≤ psi (Ik q 0) v := by
  obtain ⟨A,hA,endp⟩ := Kpz.Main.endpoint hd
  let C := max 1 A
  have hC : 1 ≤ C := le_max_left _ _
  have hAC : A ≤ C := le_max_right _ _
  refine ⟨C,hC,?_⟩
  intro q hH h0 htr h hh hcut
  have hcs := csharp_pos d
  have h1 : h ≤ 1 := by
    have ht : csharp d/(6*exp 1) ≤ 1 := (div_le_one (by positivity)).mpr
      ((csharp_le_one d).trans (by linarith [show 1 ≤ exp 1 from Real.one_le_exp (by norm_num)]))
    have hp := pow_le_pow_left₀ (div_nonneg hcs.le (by positivity)) ht 3
    linarith
  apply spectral_window_of_clipped (Ik_univ hH h0 htr 0) hcs ((csharp_le_one d).trans hC)
    hh hcut (momentum_clipped_lower hd hH h0 htr hh h1 (by simp [Dk,hh.le]))
  intro v hv hve
  have H := endp q hH h0 htr 0 v hv hve
  apply H.trans
  exact mul_le_mul (mul_le_mul_of_nonneg_right hAC (Real.rpow_nonneg hv.le _))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hAC (Phi_nonneg _))) (exp_pos _).le (by positivity)

end Kpz.Transport
