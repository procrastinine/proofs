import Kpz.Setting.Reflect
import Kpz.Setting.Swap

/-!
# Symmetry of `S_k` (lem:ward)

With the reality of the charge correlations (`ct_eq`, `Kpz/Setting/Reality.lean`):

* `charFun_Sk_eq`: `∫ e^{iωt} dS_k = Σ_x cos(kx) c_t(x)`, a real number
  (`= Σ_x e^{ikx} c_t(x)`, since `c_t` is even);
* `Sk_symm`: `S_k` is symmetric under `ω ↦ -ω`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Matrix Filter Topology MeasureTheory Kpz.Lax
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace Kpz.Fibre

open Kpz.Rows Kpz.Setting

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

end Kpz.Fibre

namespace Kpz.Setting.Bond

open Kpz.Rows Kpz.Fibre

variable {d : ℕ} [NeZero d] {η : Bond d} {q : Matrix (Fin d) (Fin d) ℂ}

/-- `Im φ^{e,e}_k(t) = 0` when the charge correlation is even in the position. -/
theorem im_phi_ev_of_even (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) (k : ℝ) {t : ℝ}
    (hev : ∀ x : ℤ, η.ct q t (-x) = η.ct q t x) : (η.phi (ev q) (ev q) k t).im = 0 := by
  have hterm0 : ∀ m : ℤ, Setting.ph k m * ⟪ev q, η.U t (Sh m (ev q))⟫_ℂ
      = Setting.ph k m * ((η.ct q t m : ℝ) : ℂ) :=
    fun m => by rw [η.inner_ev_U_Sh_ev hqH hq0, ← η.ct_eq hqH, hev]
  have hphi : η.phi (ev q) (ev q) k t = ∑' m : ℤ, Setting.ph k m * ((η.ct q t m : ℝ) : ℂ) := by
    unfold Bond.phi; exact tsum_congr hterm0
  have hsum : Summable fun m : ℤ => Setting.ph k m * ((η.ct q t m : ℝ) : ℂ) :=
    (η.phi_summable (ev_mem_L0 hq) (ev_mem_L0 (q := q) hq).1 k t).congr hterm0
  have hterm : ∀ m : ℤ, Complex.imCLM (Setting.ph k m * ((η.ct q t m : ℝ) : ℂ))
      = -(Real.sin (k * m) * η.ct q t m) := by
    intro m
    show (Setting.ph k m * ((η.ct q t m : ℝ) : ℂ)).im = _
    rw [Complex.mul_im, ph_re, ph_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hodd : ∑' m : ℤ, Real.sin (k * m) * η.ct q t m = 0 := by
    have h := (Equiv.neg ℤ).tsum_eq (fun m : ℤ => Real.sin (k * m) * η.ct q t m)
    have hneg : ∀ m : ℤ, Real.sin (k * ((-m : ℤ) : ℝ)) * η.ct q t (-m)
        = -(Real.sin (k * m) * η.ct q t m) := by
      intro m
      rw [hev]; push_cast; rw [mul_neg, Real.sin_neg]; ring
    simp only [Equiv.neg_apply] at h
    rw [tsum_congr hneg, tsum_neg] at h
    linarith
  rw [hphi, show ∀ z : ℂ, z.im = Complex.imCLM z from fun z => rfl,
    Complex.imCLM.map_tsum hsum, tsum_congr hterm, tsum_neg, hodd, neg_zero]

/-- **lem:ward** when the charge correlation is even in the position: `∫ e^{iωt} dS_k(ω) = Σ_x cos(kx) c_t(x)`; in
particular it is real. -/
theorem charFun_Sk_of_even (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) (k : ℝ) {t : ℝ}
    (hev : ∀ x : ℤ, η.ct q t (-x) = η.ct q t x) :
    charFun (η.Sk q k) t = ((∑' x : ℤ, Real.cos (k * x) * η.ct q t x : ℝ) : ℂ) := by
  rw [η.charFun_Sk hq]
  apply Complex.ext
  · rw [Complex.ofReal_re, η.re_phi_ev hqH hq0 hq]
  · rw [Complex.ofReal_im, im_phi_ev_of_even hqH hq0 hq k hev]

/-- `Im φ^{e,e}_k(t) = 0` for a reflection-symmetric bond. -/
theorem im_phi_ev (hR : rv η.h = η.h) (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) (k t : ℝ) :
    (η.phi (ev q) (ev q) k t).im = 0 :=
  im_phi_ev_of_even hqH hq0 hq k (ct_even hR t)

/-- **lem:ward** for a reflection-symmetric bond: `∫ e^{iωt} dS_k(ω) = Σ_x cos(kx) c_t(x)`; in
particular it is real. -/
theorem charFun_Sk_eq (hR : rv η.h = η.h) (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0)
    (k t : ℝ) : charFun (η.Sk q k) t = ((∑' x : ℤ, Real.cos (k * x) * η.ct q t x : ℝ) : ℂ) :=
  charFun_Sk_of_even hqH hq0 hq k (ct_even hR t)

/-- **lem:ward** for a reflection-symmetric bond: `S_k` is symmetric under `ω ↦ -ω`. -/
theorem Sk_symm (hR : rv η.h = η.h) (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) (k : ℝ) :
    (η.Sk q k).map (fun ω => -ω) = η.Sk q k := by
  haveI := η.Sk_prob hqH hq0 hq k
  have e : (fun ω : ℝ => -ω) = fun ω : ℝ => (-1 : ℝ) * ω := by funext ω; ring
  rw [e]
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_map_mul, neg_one_mul, charFun_neg, charFun_Sk_eq hR hqH hq0 hq,
    Complex.conj_ofReal]

/-- **lem:ward**: `I_k({0}) = 0` when `D_k ≠ 0` (i.e. `k ≠ 0` in `𝕋`). -/
theorem Ik_singleton_zero (hc : η.Conserves q) (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0)
    {k : ℝ} (hk : Dk k ≠ 0) : η.Ik q k {0} = 0 := by
  have h := congrArg (fun m : Measure ℝ => m {0}) (η.Sk_ward hc hqH hq0 hq k)
  simp only [Measure.smul_apply, smul_eq_mul] at h
  rw [withDensity_apply _ (measurableSet_singleton 0), Measure.restrict_singleton,
    lintegral_smul_measure, lintegral_dirac] at h
  have h' : ENNReal.ofReal (Dk k ^ 2) * η.Ik q k {0} = 0 := by rw [← h]; simp
  refine (mul_eq_zero.1 h').resolve_left ?_
  rw [ENNReal.ofReal_eq_zero, not_le]
  exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hk))

/-- **lem:ward**: `S_0 = δ_0`. -/
theorem Sk_zero (hc : η.Conserves q) (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) :
    η.Sk q 0 = Measure.dirac 0 := by
  haveI := η.Sk_prob hqH hq0 hq 0
  have hw := η.Sk_ward hc hqH hq0 hq 0
  have hD : Dk 0 = 0 := by simp [Dk]
  rw [hD] at hw
  have hw' : (η.Sk q 0).withDensity (fun ω => ENNReal.ofReal (ω ^ 2)) = 0 := by
    rw [hw]; simp
  have hae : (fun ω : ℝ => ENNReal.ofReal (ω ^ 2)) =ᵐ[η.Sk q 0] 0 :=
    (withDensity_eq_zero_iff (by fun_prop)).1 hw'
  have hae' : ∀ᵐ ω ∂(η.Sk q 0), ω ∈ ({0} : Set ℝ) := hae.mono fun ω h => by
    have h2 : ω ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.1 h
    exact (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h2 (sq_nonneg ω))
  have h1 : η.Sk q 0 {0} = 1 :=
    (prob_compl_eq_zero_iff (measurableSet_singleton 0)).1 (mem_ae_iff.1 hae')
  rw [← Measure.restrict_eq_self_of_ae_mem hae', Measure.restrict_singleton, h1, one_smul]

end Kpz.Setting.Bond

namespace Kpz.Fibre

open Kpz.Rows Kpz.Setting

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

/-- `Im φ^{e,e}_k(t) = 0`. -/
theorem im_phi_ev (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) (k t : ℝ) :
    ((swapBond d).phi (ev q) (ev q) k t).im = 0 :=
  Bond.im_phi_ev swapBond_rv_h hqH hq0 hq k t

/-- **lem:ward**: `∫ e^{iωt} dS_k(ω) = Σ_x cos(kx) c_t(x)`; in particular it is real. -/
theorem charFun_Sk_eq (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0)
    (k t : ℝ) : charFun (Sk q k) t = ((∑' x : ℤ, Real.cos (k * x) * ct q t x : ℝ) : ℂ) :=
  Bond.charFun_Sk_eq swapBond_rv_h hqH hq0 hq k t

/-- **lem:ward**: `S_k` is symmetric under `ω ↦ -ω`. -/
theorem Sk_symm (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) (k : ℝ) :
    (Sk q k).map (fun ω => -ω) = Sk q k :=
  Bond.Sk_symm swapBond_rv_h hqH hq0 hq k

/-- **lem:ward**: `I_k({0}) = 0` when `D_k ≠ 0` (i.e. `k ≠ 0` in `𝕋`). -/
theorem Ik_singleton_zero (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0)
    {k : ℝ} (hk : Dk k ≠ 0) : Ik q k {0} = 0 :=
  (swapBond d).Ik_singleton_zero (swap_conserves q) hqH hq0 hq hk

/-- **lem:ward**: `S_0 = δ_0`. -/
theorem Sk_zero (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) :
    Sk q 0 = Measure.dirac 0 :=
  (swapBond d).Sk_zero (swap_conserves q) hqH hq0 hq

end Kpz.Fibre
