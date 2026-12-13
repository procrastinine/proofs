import Kpz.Setting.Corr
import Kpz.Setting.OpenChain

/-!
# The momentum response of a local charge

The normalized charge has orthogonal translates. Its time correlation at each
momentum is positive definite by the finite Fejér sum in `Bond.phi_posdef`.
This already bounds the cosine transform in absolute value by one.
-/

noncomputable section
open Matrix Filter Topology Kpz.Lax
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Fibre

open Kpz.CurrentBound Kpz.Rows Kpz.Setting

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

lemma ev_mem_L0 (hq : trace q = 0) : ev q ∈ L0 d := by
  unfold ev
  exact Submodule.smul_mem _ _ ⟨mem_Loc_of_mem (qv_mem (q := q) 0), qv_mem_H0 hq 0⟩

lemma inner_ev_Sh_ev (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) (m : ℤ) :
    ⟪ev q, Sh m (ev q)⟫_ℂ = if m = 0 then 1 else 0 := by
  have hchi := chi_pos hqH hq0
  unfold ev
  rw [map_smul, inner_smul_left, inner_smul_right, conj_inv_sqrt, Sh_qv, inner_qv_qv hqH hq,
    zero_add]
  by_cases h : m = 0
  · rw [ite_eq_left h, ite_eq_left h.symm]
    have := inv_sqrt_mul_inv_sqrt_mul hchi (1 : ℂ)
    rw [mul_one] at this; exact this
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]; simp

/-! ### The Fourier transform of `S_k` -/

lemma ph_re (k : ℝ) (m : ℤ) : (Setting.ph k m).re = Real.cos (k * m) := by
  have e : -(Complex.I * (k : ℂ) * (m : ℂ)) = ((-(k * m) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [Setting.ph, e, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

lemma ph_im (k : ℝ) (m : ℤ) : (Setting.ph k m).im = -Real.sin (k * m) := by
  have e : -(Complex.I * (k : ℂ) * (m : ℂ)) = ((-(k * m) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [Setting.ph, e, Complex.exp_ofReal_mul_I_im, Real.sin_neg]

end Kpz.Fibre

namespace Kpz.Setting.Bond

open Kpz.CurrentBound Kpz.Rows Kpz.Fibre

variable {d : ℕ} [NeZero d] (η : Bond d) {q : Matrix (Fin d) (Fin d) ℂ}

/-- Tracial reality holds in every finite frame containing both sites. Taking the
strong limit of the open-chain evolution gives the same property for a general bond. -/
theorem corr_real (hqH : qᴴ = q) (t : ℝ) (x : ℤ) :
    conj ⟪qv q x, η.U t (qv q 0)⟫_ℂ = ⟪qv q x, η.U t (qv q 0)⟫_ℂ := by
  have h := (tendsto_const_nhds (x := qv q x)).inner (𝕜 := ℂ) (η.tendsto_UΛ t (qv q 0))
  refine tendsto_nhds_unique (h.star) (h.congr' ?_)
  filter_upwards [eventually_ge_atTop x.natAbs] with n hn
  let b : ℤ := -(n : ℤ)
  let L := 2 * n + 1
  have inside (y : ℤ) (hy : y.natAbs ≤ n) : b ≤ y ∧ y < b + L := by
    dsimp [b, L]; omega
  have e (y : ℤ) (hy : y.natAbs ≤ n) : emb b L (toMat b L (qv q y)) = qv q y :=
    emb_eq_of_mem (HL_mono (Iv_one_subset y b L (inside y hy).1 (inside y hy).2) (qv_mem y))
  have herm (y : ℤ) (hy : y.natAbs ≤ n) :
      (toMat b L (qv q y))ᴴ = toMat b L (qv q y) := by
    rw [toMat_qv (inside y hy).1 (inside y hy).2, conjTranspose_loc, hqH]
  have hz : (0 : ℤ).natAbs ≤ n := by simp
  change ⟪qv q x, η.UΛ b L t (qv q 0)⟫_ℂ = conj ⟪qv q x, η.UΛ b L t (qv q 0)⟫_ℂ
  rw [← e x hn, ← e 0 hz, ← η.emb_evo, inner_emb, map_mul, map_inv₀, map_pow,
    map_natCast, ← Complex.star_def, ← trace_conjTranspose, Matrix.conjTranspose_mul,
    Kpz.Singlet.evo_conjTranspose (η.HZ_conjTranspose b L), herm 0 hz, herm x hn, herm x hn,
    trace_mul_comm]

lemma corr_im (hqH : qᴴ = q) (t : ℝ) (x : ℤ) : (⟪qv q x, η.U t (qv q 0)⟫_ℂ).im = 0 := by
  have := congrArg Complex.im (η.corr_real hqH t x)
  rw [Complex.conj_im] at this; linarith

/-- `c_t(x) = ⟨q_x, U_t q_0⟩/χ`: the correlation is real. -/
theorem ct_eq (hqH : qᴴ = q) (t : ℝ) (x : ℤ) :
    ((η.ct q t x : ℝ) : ℂ) = ⟪qv q x, η.U t (qv q 0)⟫_ℂ / (chi q : ℂ) := by
  unfold ct
  apply Complex.ext
  · rw [Complex.ofReal_re, Complex.div_ofReal_re]
  · rw [Complex.ofReal_im, Complex.div_ofReal_im, η.corr_im hqH, zero_div]

lemma phi_ev_zero (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) (k : ℝ) :
    η.phi (ev q) (ev q) k 0 = 1 := by
  unfold phi
  simp_rw [η.U_zero, inner_ev_Sh_ev hqH hq0 hq]
  rw [tsum_eq_single 0 (fun m hm => by rw [ite_eq_right hm, mul_zero]), ite_eq_left rfl, ph_zero, mul_one]

lemma inner_ev_U_Sh_ev (hqH : qᴴ = q) (hq0 : q ≠ 0) (t : ℝ) (m : ℤ) :
    ⟪ev q, η.U t (Sh m (ev q))⟫_ℂ = ⟪qv q (-m), η.U t (qv q 0)⟫_ℂ / (chi q : ℂ) := by
  have hchi := chi_pos hqH hq0
  have hne : ((chi q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hchi.ne'
  unfold ev
  rw [map_smul, map_smul, inner_smul_left, inner_smul_right, conj_inv_sqrt, Sh_qv, zero_add]
  have e : ⟪qv q 0, η.U t (qv q m)⟫_ℂ = ⟪qv q (-m), η.U t (qv q 0)⟫_ℂ := by
    rw [η.inner_qv_U (-m) t, neg_neg, Sh_qv, zero_add]
  rw [e]
  have := inv_sqrt_mul_inv_sqrt_mul hchi (⟪qv q (-m), η.U t (qv q 0)⟫_ℂ / (chi q : ℂ))
  rw [mul_div_cancel₀ _ hne] at this
  exact this

/-- `Re φ^{e,e}_k(t) = Σ_x cos(kx) c_t(x)` (lem:ward). -/
theorem re_phi_ev (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) (k t : ℝ) :
    (η.phi (ev q) (ev q) k t).re = ∑' x : ℤ, Real.cos (k * x) * η.ct q t x := by
  have hphi : η.phi (ev q) (ev q) k t
      = ∑' m : ℤ, ph k m * (⟪qv q (-m), η.U t (qv q 0)⟫_ℂ / (chi q : ℂ)) := by
    unfold phi
    exact tsum_congr fun m => by rw [η.inner_ev_U_Sh_ev hqH hq0]
  have hsum : Summable fun m : ℤ =>
      ph k m * (⟪qv q (-m), η.U t (qv q 0)⟫_ℂ / (chi q : ℂ)) := by
    have := η.phi_summable (ev_mem_L0 hq) (ev_mem_L0 (q := q) hq).1 k t
    refine this.congr fun m => by rw [η.inner_ev_U_Sh_ev hqH hq0]
  have hterm : ∀ m : ℤ, Complex.reCLM (ph k m * (⟪qv q (-m), η.U t (qv q 0)⟫_ℂ / (chi q : ℂ)))
      = Real.cos (k * ((-m : ℤ) : ℝ)) * η.ct q t (-m) := by
    intro m
    show (ph k m * (⟪qv q (-m), η.U t (qv q 0)⟫_ℂ / (chi q : ℂ))).re = _
    rw [Complex.mul_re, ph_re, ph_im, Complex.div_ofReal_re, Complex.div_ofReal_im,
      η.corr_im hqH t (-m)]
    unfold ct; push_cast; rw [mul_neg, Real.cos_neg]; ring
  rw [hphi, show ∀ z : ℂ, z.re = Complex.reCLM z from fun z => rfl, Complex.reCLM.map_tsum hsum,
    tsum_congr hterm]
  exact (Equiv.neg ℤ).tsum_eq (fun x : ℤ => Real.cos (k * x) * η.ct q t x)

/-- The susceptibility-normalized spatial cosine transform has modulus at most one
for every momentum and every time. -/
theorem abs_cosine_ct_le_one (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) (k t : ℝ) :
    |∑' x : ℤ, Real.cos (k * x) * η.ct q t x| ≤ 1 := by
  rw [← η.re_phi_ev hqH hq0 hq]
  have h := (η.phi_posdef (ev_mem_L0 hq) k).abs_re_le t
  rwa [η.phi_ev_zero hqH hq0 hq, Complex.one_re] at h

end Kpz.Setting.Bond
