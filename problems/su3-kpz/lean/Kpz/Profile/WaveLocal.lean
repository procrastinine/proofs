import Kpz.Profile.WaveResolution

/-!
# A single local vector suffices for resolution

Taking the real part of the overlap with the charge and averaging the two
opposite momenta leaves a finite cosine polynomial. A local vector has the
same coefficients at every momentum. Thus bounds obtained almost everywhere
pass to the whole interval, including both endpoints and momentum zero.
-/
noncomputable section
open Real Matrix MeasureTheory Filter Set
open scoped Topology InnerProductSpace
namespace Kpz.Profile

open Kpz.Transport Kpz.Setting Kpz.Rows Kpz.Fibre
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

/-- Real overlap between the charge and a wave obtained from a tracial vector. -/
def localAmplitude (q : Matrix (Fin d) (Fin d) ℂ) (B : Hs d) (k : ℝ) : ℝ :=
  (⟪ev q, fib k B⟫_ℂ).re

/-- A single local approximation, uniform in the sense that the vector B is
independent of momentum. The errors can be proved outside exceptional null sets. -/
def LocalApproximation (q : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1/100 → ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℝ in atTop,
    ∃ (n : ℕ) (B : Hs d), 0 < n ∧ (n:ℝ) ≤ N^(2+16*α) ∧
      B ∈ HL (Iv (-(n:ℤ)) (2*n+1)) ∧
      (∀ᵐ k : ℝ, |localAmplitude q B k| ≤ 2) ∧
      (∀ᵐ k : ℝ, |k| ≤ N^(-2+1/10:ℝ) →
        |chargeCos q k (N^3) - localAmplitude q B k| ≤
          C * Dk k^2 * N^(4-α/2) + C * N^(-100:ℝ))

private lemma localAmplitude_continuous {B : Hs d} {n : ℕ}
    (hB : B ∈ HL (Iv (-(n:ℤ)) (2*n+1))) : Continuous (localAmplitude q B) := by
  have hf : Continuous (fun k => fib k B) := by
    simp_rw [fib_eq_sum _ hB]
    exact continuous_finsetSum _ fun j _ => (Fibre.continuous_ph j).smul continuous_const
  exact Complex.continuous_re.comp (continuous_const.inner hf)

private lemma cosine_average (j : ℤ) (k : ℝ) (z : ℂ) :
    ((Fibre.ph k j * z).re + (Fibre.ph (-k) j * z).re) / 2 =
      z.re * cos ((j.natAbs:ℝ)*k) := by
  have hh : |(j:ℝ)| = (j.natAbs:ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have he : cos ((j.natAbs:ℝ)*k) = cos (k*j) := by
    rw [← hh]
    rcases abs_cases (j:ℝ) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h, mul_comm]
    · rw [h, neg_mul, Real.cos_neg, mul_comm]
  have hp (x : ℝ) : Fibre.ph x j = Complex.exp (((x*j:ℝ):ℂ) * Complex.I) := by
    simp [Fibre.ph]
  rw [hp, hp, Complex.mul_re, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im,
    neg_mul, Real.cos_neg, Real.sin_neg, he]
  ring

theorem localAmplitude_polynomial {B : Hs d} {n : ℕ}
    (hB : B ∈ HL (Iv (-(n:ℤ)) (2*n+1))) (q : Matrix (Fin d) (Fin d) ℂ) :
    ∃ u : ℕ → ℝ, ∀ k : ℝ, cosinePolynomial n u k =
      (localAmplitude q B k + localAmplitude q B (-k)) / 2 := by
  let s := Finset.Ico (-(n:ℤ)) (-(n:ℤ) + (↑(2*n+1 : ℕ) : ℤ))
  let z := fun j => ⟪ev q, comp j B⟫_ℂ
  let u := fun l : ℕ => ∑ j ∈ s with j.natAbs = l, (z j).re
  have hs : ∀ j ∈ s, j.natAbs ∈ Finset.range (n+1) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    rw [Finset.mem_range]
    omega
  have he (k : ℝ) : localAmplitude q B k = ∑ j ∈ s, (Fibre.ph k j * z j).re := by
    rw [localAmplitude, fib_eq_sum _ hB, inner_sum, Complex.re_sum]
    simp only [inner_smul_right, s, z]
  refine ⟨u, fun k => ?_⟩
  rw [he, he, ← Finset.sum_add_distrib, Finset.sum_div]
  simp_rw [cosine_average]
  rw [← Finset.sum_fiberwise_of_maps_to hs]
  unfold cosinePolynomial
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold u
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]

private lemma bound_everywhere {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ᵐ x : ℝ, f x ≤ g x) (x : ℝ) : f x ≤ g x := by
  have he : (fun k => min (f k) (g k)) =ᵐ[volume] f := h.mono fun _ hk => min_eq_left hk
  exact min_eq_left_iff.mp (congrFun (Measure.eq_of_ae_eq he (hf.min hg) hf) x)

private lemma bound_closed_interval {f g : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ᵐ x : ℝ, |x| ≤ R → f x ≤ g x) {x : ℝ} (hx : |x| ≤ R) : f x ≤ g x := by
  have he : (fun k => min (f k) (g k)) =ᵐ[volume.restrict (Icc (-R) R)] f :=
    (ae_restrict_iff' measurableSet_Icc).mpr
      (h.mono fun _ hk hx => min_eq_left (hk (abs_le.mpr hx)))
  exact min_eq_left_iff.mp (Measure.eqOn_Icc_of_ae_eq volume (by linarith : -R ≠ R) he
    (hf.min hg).continuousOn hf.continuousOn (abs_le.mp hx))

/-- Almost-everywhere estimates for the wave of one local vector give the
trigonometric approximation simultaneously at every momentum. -/
theorem local_polynomial_at (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0)
    {N α C : ℝ} (hN : 0 < N) {n : ℕ} {B : Hs d}
    (hB : B ∈ HL (Iv (-(n:ℤ)) (2*n+1))) (hb : ∀ᵐ k : ℝ, |localAmplitude q B k| ≤ 2)
    (hu : ∀ᵐ k : ℝ, |k| ≤ N^(-2+1/10:ℝ) →
      |chargeCos q k (N^3) - localAmplitude q B k| ≤
        C * Dk k^2 * N^(4-α/2) + C * N^(-100:ℝ)) :
    ∃ u : ℕ → ℝ, (∀ k, |cosinePolynomial n u k| ≤ 2) ∧
      (∀ p : ℝ, |p| ≤ N^(1/10:ℝ) →
        |chargeCos q (p / N^2) (N^3) - cosinePolynomial n u (p / N^2)| ≤
          C * Dk (p / N^2)^2 * N^(4-α/2) + C * N^(-100:ℝ)) := by
  obtain ⟨u, he⟩ := localAmplitude_polynomial hB q
  have hc := localAmplitude_continuous (q := q) hB
  refine ⟨u, ?_, ?_⟩
  · intro k
    have hl := bound_everywhere hc.abs (continuous_const (y := (2:ℝ))) hb
    rw [he, abs_le]
    constructor <;> linarith only [abs_le.mp (hl k), abs_le.mp (hl (-k))]
  · intro p hp
    let k := p / N^2
    have hk : |k| ≤ N^(-2+1/10:ℝ) := by
      unfold k
      rw [abs_div, abs_of_pos (sq_pos_of_pos hN), div_le_iff₀ (sq_pos_of_pos hN),
        ← Real.rpow_natCast N 2, ← Real.rpow_add hN]
      norm_num
      exact hp
    have hl := @bound_closed_interval (fun l => |chargeCos q l (N^3) - localAmplitude q B l|)
      (fun l => C * Dk l^2 * N^(4-α/2) + C * N^(-100:ℝ)) _
      (Real.rpow_pos_of_pos hN _) ((chargeCos_continuous hd hH h0 htr _).sub hc).abs
        (by have := Dk_continuous; fun_prop) hu
    have h₁ := hl hk
    have h₂ := hl (x := -k) (by simpa only [abs_neg] using hk)
    have e₁ : chargeCos q (-k) (N^3) = chargeCos q k (N^3) := by simp [chargeCos, neg_mul]
    have e₂ : Dk (-k) = Dk k := by simp [Dk, neg_div]
    rw [e₁, e₂] at h₂
    rw [he, abs_le]
    change -_ ≤ chargeCos q k _ - (localAmplitude q B k + localAmplitude q B (-k)) / 2 ∧
      chargeCos q k _ - (localAmplitude q B k + localAmplitude q B (-k)) / 2 ≤ _
    constructor <;> linarith only [abs_le.mp h₁, abs_le.mp h₂]

theorem LocalApproximation.trigonometric (h : LocalApproximation q) (hd : 2 ≤ d)
    (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0) : TrigonometricApproximation q := by
  intro α ha ha'
  obtain ⟨C, hC, hr⟩ := h α ha ha'
  refine ⟨C, hC, ?_⟩
  filter_upwards [hr, eventually_gt_atTop (0:ℝ)] with N hrN hN
  obtain ⟨n, B, hn, hnN, hB, hb, hu⟩ := hrN
  obtain ⟨u,hu,hp⟩ := local_polynomial_at hd hH h0 htr hN hB hb hu
  exact ⟨n,u,hn,hnN,hu,hp⟩

end Kpz.Profile
