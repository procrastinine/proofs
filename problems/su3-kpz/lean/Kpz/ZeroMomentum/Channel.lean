import Kpz.Rows.Channel
import Kpz.ZeroMomentum.Row

/-!
# The row inequality for a general one-site channel

`ChannelRow` collects what the row of a gate must satisfy for the argument at zero wavevector:
it commutes with the dynamics, and the overlaps of the charge and the current with the
vectors `b_n` are combinations of powers of numbers `ν_i ∈ (-1, 1)`. With `z = e^{-ik}` put

`G(k) = χ^{-1} |c| |Σ_i A_i/(1-ν_i z)|`,  `H(k)² = χ^{-1} Σ_i A_i (1+ν_i)/|1-ν_i z|²`.

* `ChannelRow.row`: `G(k) ≤ H(k) I_k([-h,h])^{1/2} + ∫_{|ω|≥h} dI_k/|ω|` for every `k`.
* `ChannelRow.floor`: `G(k) D_k² ≤ ∫ |ω| dS_k` for every `k`.
-/

noncomputable section

open Filter Topology Matrix MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace Kpz.ZeroMomentum

open Kpz.CurrentBound Kpz.Fibre Kpz.Rows Kpz.Setting Kpz.Lax

/-- `2 Re((1-z)/(1-νz)) = (1+ν) D_k²/|1-νz|²` for `z = e^{-ik}`. -/
lemma two_re_div {ν : ℝ} (hν : |ν| < 1) (k : ℝ) :
    2 * ((1 - Complex.exp (-(k : ℂ) * Complex.I))
        / (1 - ν * Complex.exp (-(k : ℂ) * Complex.I))).re
      = (1 + ν) / ‖1 - ν * Complex.exp (-(k : ℂ) * Complex.I)‖ ^ 2 * Dk k ^ 2 := by
  have harg : -(k : ℂ) * Complex.I = ((-k : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hzre : (Complex.exp (-(k : ℂ) * Complex.I)).re = Real.cos k := by
    rw [harg, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have hzim : (Complex.exp (-(k : ℂ) * Complex.I)).im = -Real.sin k := by
    rw [harg, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  have hcs := Real.sin_sq_add_cos_sq k
  rw [Complex.div_re, ← Complex.normSq_eq_norm_sq, Dk_sq]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hzre, hzim]
  rw [← add_div, ← mul_div_assoc, div_mul_eq_mul_div]
  congr 1
  linear_combination (2 * ν) * hcs

lemma denominator_ne {ν : ℝ} (hν : |ν| < 1) (k : ℝ) :
    1 - (ν : ℂ) * Complex.exp (-(k : ℂ) * Complex.I) ≠ 0 := by
  intro h
  have h1 : (ν : ℂ) * Complex.exp (-(k : ℂ) * Complex.I) = 1 := by linear_combination -h
  have h2 := congrArg norm h1
  rw [norm_mul, norm_wave, mul_one, norm_one, Complex.norm_real, Real.norm_eq_abs] at h2
  linarith

/-- `Re((1-ν)/(1-νz)) ≥ 1/2` for `z = e^{-ik}`, `0 ≤ ν ≤ 1 - D_k`. -/
lemma half_le_re {ν : ℝ} (hν : 0 ≤ ν) {k : ℝ} (hk : Dk k ≤ 1 - ν) (hν1 : ν < 1) :
    1 / 2 ≤ (((1 - ν : ℝ) : ℂ) / (1 - ν * Complex.exp (-(k : ℂ) * Complex.I))).re := by
  have harg : -(k : ℂ) * Complex.I = ((-k : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hzre : (Complex.exp (-(k : ℂ) * Complex.I)).re = Real.cos k := by
    rw [harg, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have hzim : (Complex.exp (-(k : ℂ) * Complex.I)).im = -Real.sin k := by
    rw [harg, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  have hcs := Real.sin_sq_add_cos_sq k
  have hD := Dk_sq k
  have hD0 := Dk_nonneg k
  have hne := denominator_ne (abs_lt.2 ⟨by linarith, hν1⟩) k
  have hpos := Complex.normSq_pos.2 hne
  have hN : Complex.normSq (1 - ν * Complex.exp (-(k : ℂ) * Complex.I))
      = (1 - ν) ^ 2 + ν * Dk k ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hzre, hzim, hD]
    linear_combination ν ^ 2 * hcs
  rw [Complex.div_re, ← add_div, le_div_iff₀ hpos, hN]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hzre, hzim]
  have h1 : ν * Dk k ≤ 1 - ν := (mul_le_of_le_one_left hD0 hν1.le).trans hk
  have h2 : (ν * Dk k) ^ 2 ≤ (1 - ν) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have h3 : Real.cos k = 1 - Dk k ^ 2 / 2 := by rw [hD]; ring
  rw [h3]
  nlinarith

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]

/-- A gate whose row commutes with the dynamics of the bond `η`, with overlaps
`⟨q_0, b_n⟩ = Σ_i A_i ν_i^n` and `⟨j_0, b_{n+1}⟩ = c Σ_i A_i ν_i^n`. -/
structure ChannelRow (G : Gate α d) (η : Bond d) (Q : Matrix α α ℂ)
    (q : Matrix (Fin d) (Fin d) ℂ) {κ : Type} [Fintype κ] (ν A : κ → ℝ) (c : ℂ) : Prop where
  telescopes : G.Telescopes η
  comm : Commute G.R (auxHom α (Fin d) Q + siteHom α (Fin d) q)
  radius : ∀ i, |ν i| < 1
  nonneg : ∀ i, 0 ≤ A i
  charge : ∀ n : ℕ, ((d : ℂ) ^ 1)⁻¹
    * trace ((loc (0 : Fin 1) q)ᴴ * G.Tb (G.channel^[n] Q) 1) = ∑ i, (A i : ℂ) * (ν i : ℂ) ^ n
  current : ∀ n : ℕ, ((d : ℂ) ^ 2)⁻¹ * trace ((η.jcur2 q)ᴴ * G.Tb (G.channel^[n] Q) 1)
    = c * ∑ i, (A i : ℂ) * (ν i : ℂ) ^ n

namespace ChannelRow

variable {G : Gate α d} {η : Bond d} {Q : Matrix α α ℂ} {q : Matrix (Fin d) (Fin d) ℂ}
  {κ : Type} [Fintype κ] {ν A : κ → ℝ} {c : ℂ}

/-- The current overlap divided by `D_k`. -/
def flux (q : Matrix (Fin d) (Fin d) ℂ) (ν A : κ → ℝ) (c : ℂ) (k : ℝ) : ℝ :=
  (chi q)⁻¹ * ‖c‖ * ‖∑ i, (A i : ℂ) / (1 - ν i * Complex.exp (-(k : ℂ) * Complex.I))‖

/-- The square of the charge defect divided by `D_k²`. -/
def defect (q : Matrix (Fin d) (Fin d) ℂ) (ν A : κ → ℝ) (k : ℝ) : ℝ :=
  (chi q)⁻¹ * ∑ i, A i * ((1 + ν i) / ‖1 - ν i * Complex.exp (-(k : ℂ) * Complex.I)‖ ^ 2)

lemma flux_zero (hν : ∀ i, |ν i| < 1) (hA : ∀ i, 0 ≤ A i) :
    flux q ν A c 0 = (chi q)⁻¹ * ‖c‖ * ∑ i, A i / (1 - ν i) := by
  unfold flux
  congr 1
  have e : ∑ i, (A i : ℂ) / (1 - ν i * Complex.exp (-((0 : ℝ) : ℂ) * Complex.I))
      = ((∑ i, A i / (1 - ν i) : ℝ) : ℂ) := by
    push_cast
    simp
  rw [e, Complex.norm_real, Real.norm_of_nonneg]
  exact Finset.sum_nonneg fun i _ => div_nonneg (hA i) (by linarith [(abs_lt.1 (hν i)).2])

lemma defect_zero : defect q ν A 0 = (chi q)⁻¹ * ∑ i, A i * ((1 + ν i) / (1 - ν i) ^ 2) := by
  unfold defect
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, mul_one, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]

omit [NeZero d] in
/-- The overlap with the current for wavevectors below the gap of the channel. -/
lemma le_flux (hχ : 0 ≤ chi q) {p : κ → ℝ} (hp : ∀ i, 0 ≤ p i) (h0 : ∀ i, 0 ≤ ν i) (h1 : ∀ i, ν i < 1) {k : ℝ}
    (hk : ∀ i, Dk k ≤ 1 - ν i) :
    (chi q)⁻¹ * ‖c‖ * (1 / 2 * ∑ i, p i) ≤ flux q ν (fun i => p i * (1 - ν i)) c k := by
  unfold flux
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (inv_nonneg.2 hχ) (norm_nonneg _))
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h5 := half_le_re (h0 i) (hk i) (h1 i)
  rw [Complex.ofReal_mul, mul_div_assoc, Complex.re_ofReal_mul]
  nlinarith [hp i]

omit [NeZero d] in
/-- The charge defect is bounded by the inverse of the gap of the channel. -/
lemma defect_le (hχ : 0 ≤ chi q) {p : κ → ℝ} (hp : ∀ i, 0 ≤ p i) (h0 : ∀ i, 0 ≤ ν i) {g : ℝ} (hg : 0 < g)
    (h1 : ∀ i, g ≤ 1 - ν i) (k : ℝ) :
    defect q ν (fun i => p i * (1 - ν i)) k ≤ (chi q)⁻¹ * (2 / g * ∑ i, p i) := by
  unfold defect
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hχ)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h2 : 0 < 1 - ν i := hg.trans_le (h1 i)
  have h3 : 1 - ν i ≤ ‖1 - (ν i : ℂ) * Complex.exp (-(k : ℂ) * Complex.I)‖ := by
    have h4 := norm_sub_norm_le (1 : ℂ) ((ν i : ℂ) * Complex.exp (-(k : ℂ) * Complex.I))
    rw [norm_one, norm_mul, norm_wave, mul_one, Complex.norm_real, Real.norm_of_nonneg (h0 i)] at h4
    exact h4
  have h5 : (1 + ν i) / ‖1 - (ν i : ℂ) * Complex.exp (-(k : ℂ) * Complex.I)‖ ^ 2 ≤ 2 / (1 - ν i) ^ 2 :=
    div_le_div₀ (by norm_num) (by linarith [h0 i]) (by positivity) (pow_le_pow_left₀ h2.le h3 2)
  calc p i * (1 - ν i) * ((1 + ν i) / ‖1 - (ν i : ℂ) * Complex.exp (-(k : ℂ) * Complex.I)‖ ^ 2)
      ≤ p i * (1 - ν i) * (2 / (1 - ν i) ^ 2) := mul_le_mul_of_nonneg_left h5 (mul_nonneg (hp i) h2.le)
    _ = 2 / (1 - ν i) * p i := by field_simp
    _ ≤ 2 / g * p i := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) hg (h1 i)) (hp i)

lemma continuous_denominator (v : ℝ) : Continuous fun k : ℝ =>
    1 - (v : ℂ) * Complex.exp (-(k : ℂ) * Complex.I) := by fun_prop

omit [NeZero d] in
lemma continuous_flux (hν : ∀ i, |ν i| < 1) : Continuous (flux q ν A c) := by
  have h1 : ∀ i, Continuous fun k : ℝ =>
      (A i : ℂ) / (1 - ν i * Complex.exp (-(k : ℂ) * Complex.I)) := fun i => by
    simp only [div_eq_mul_inv]
    exact Continuous.mul continuous_const
      (Continuous.inv₀ (continuous_denominator (ν i)) (denominator_ne (hν i)))
  have h2 : Continuous fun k : ℝ =>
      ∑ i, (A i : ℂ) / (1 - ν i * Complex.exp (-(k : ℂ) * Complex.I)) :=
    continuous_finsetSum _ fun i _ => h1 i
  exact Continuous.mul continuous_const (Continuous.norm h2)

omit [NeZero d] in
lemma continuous_defect (hν : ∀ i, |ν i| < 1) : Continuous (defect q ν A) := by
  have h1 : ∀ i, Continuous fun k : ℝ =>
      ‖1 - (ν i : ℂ) * Complex.exp (-(k : ℂ) * Complex.I)‖ ^ 2 := fun i =>
    Continuous.pow (Continuous.norm (continuous_denominator (ν i))) 2
  have h2 : ∀ i, Continuous fun k : ℝ =>
      A i * ((1 + ν i) / ‖1 - (ν i : ℂ) * Complex.exp (-(k : ℂ) * Complex.I)‖ ^ 2) := fun i =>
    Continuous.mul continuous_const (Continuous.div continuous_const (h1 i) fun k =>
      pow_ne_zero 2 (norm_ne_zero_iff.2 (denominator_ne (hν i) k)))
  have h3 : Continuous fun k : ℝ => ∑ i, A i * ((1 + ν i)
      / ‖1 - (ν i : ℂ) * Complex.exp (-(k : ℂ) * Complex.I)‖ ^ 2) :=
    continuous_finsetSum _ fun i _ => h2 i
  exact Continuous.mul continuous_const h3

variable (X : ChannelRow G η Q q ν A c)

include X

omit [Nonempty α] in
lemma defect_nonneg (hqH : qᴴ = q) (hq0 : q ≠ 0) (k : ℝ) : 0 ≤ defect q ν A k :=
  mul_nonneg (inv_nonneg.2 (chi_pos hqH hq0).le) (Finset.sum_nonneg fun i _ =>
    mul_nonneg (X.nonneg i) (div_nonneg (by linarith [(abs_lt.1 (X.radius i)).1]) (sq_nonneg _)))

lemma current_norm (hc : η.Conserves q) (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) (k : ℝ) :
    ‖⟪η.xk q k, G.Tf k (ek q k)⟫_ℂ‖ = flux q ν A c k * Dk k := by
  have h := G.current_fibre η X.comm hc hqH hq0 hq X.radius X.current k
  obtain ⟨z, hz⟩ : ∃ z, z = Complex.exp (-(k : ℂ) * Complex.I) := ⟨_, rfl⟩
  have hn : ‖z‖ = 1 := by rw [hz]; exact norm_wave k
  have hd : ‖z - 1‖ = Dk k := by rw [hz]; exact norm_z_sub_one k
  rw [h, flux, ← hz]
  have e : ∑ i, (A i : ℂ) * (z * (z - 1)) / (1 - ν i * z)
      = z * (z - 1) * ∑ i, (A i : ℂ) / (1 - ν i * z) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, norm_mul, norm_mul, norm_mul, norm_mul, hn, hd, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (chi_pos hqH hq0).le]
  ring

lemma charge_defect (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) (k : ℝ) :
    2 * (1 - (⟪ek q k, G.Tf k (ek q k)⟫_ℂ).re) = defect q ν A k * Dk k ^ 2 := by
  rw [G.charge_fibre X.comm hqH hq0 hq X.radius X.charge k, defect]
  obtain ⟨z, hz⟩ : ∃ z, z = Complex.exp (-(k : ℂ) * Complex.I) := ⟨_, rfl⟩
  have h : ∀ i, 2 * ((1 - z) / (1 - ν i * z)).re = (1 + ν i) / ‖1 - ν i * z‖ ^ 2 * Dk k ^ 2 :=
    fun i => by rw [hz]; exact two_re_div (X.radius i) k
  rw [← hz, ← Complex.ofReal_inv, Complex.add_re, Complex.one_re, Complex.re_ofReal_mul,
    Complex.re_sum, sub_add_cancel_left, mul_neg, ← mul_assoc, mul_comm 2, mul_assoc,
    Finset.mul_sum, ← mul_neg, ← Finset.sum_neg_distrib, mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, ← h i, show (A i : ℂ) * (z - 1) / (1 - ν i * z)
    = (A i : ℂ) * -((1 - z) / (1 - ν i * z)) by ring, Complex.re_ofReal_mul, Complex.neg_re]
  ring

/-- The row inequality at every wavevector. -/
theorem row (hR : rv η.h = η.h) (hc : η.Conserves q) (hqH : qᴴ = q) (hq0 : q ≠ 0)
    (hq : trace q = 0) (hι : 0 < η.iota q) (k : ℝ) {h : ℝ} (hh : 0 < h) :
    flux q ν A c k ≤ Real.sqrt (defect q ν A k)
        * Real.sqrt ((η.Ik q k (Set.Icc (-h) h)).toReal)
      + ∫ ω in {ω : ℝ | h ≤ |ω|}, |ω|⁻¹ ∂(η.Ik q k) := by
  refine η.row_limit (a := flux q ν A c) (b := fun k => Real.sqrt (defect q ν A k)) hc hqH hq0 hι
    (continuous_flux X.radius).continuousAt
    (Real.continuous_sqrt.comp (continuous_defect X.radius)).continuousAt (Real.sqrt_nonneg _) hh ?_
  filter_upwards [ae_Dk_ne_zero] with k hk
  refine η.row_bound hR hc hqH hq0 hq hk (G.norm_Tf_le k) (G.Tf_Uf η X.telescopes k)
    (Real.sqrt_nonneg _) (X.current_norm hc hqH hq0 hq k).ge (le_of_eq ?_) hh
  rw [X.charge_defect hqH hq0 hq, mul_pow, Real.sq_sqrt (X.defect_nonneg hqH hq0 k)]

/-- The floor for the first moment at every wavevector. -/
theorem floor (hc : η.Conserves q) (hqH : qᴴ = q) (hq0 : q ≠ 0)
    (hq : trace q = 0) (hι : 0 < η.iota q) (k : ℝ) :
    flux q ν A c k * Dk k ^ 2 ≤ m1 (η.Sk q k) := by
  have h := (η.fibreData hc hq k).floor_abstract hι (η.Ik_univ hc hqH hq0 k) (Dk_nonneg k)
    (η.Sk_ward hc hqH hq0 hq k) (G.Tf k) (G.norm_Tf_le k)
    (fun B hB => G.Tf_Pk η X.telescopes k hB)
  rw [X.current_norm hc hqH hq0 hq] at h
  exact (by ring : flux q ν A c k * Dk k ^ 2 = Dk k * (flux q ν A c k * Dk k)).trans_le h

end ChannelRow

end Kpz.ZeroMomentum
