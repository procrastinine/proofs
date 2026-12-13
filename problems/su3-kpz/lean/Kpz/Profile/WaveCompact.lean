import Kpz.Profile.WaveDyadic
import Kpz.Profile.WaveLocal
import Kpz.Profile.WaveMoments
import Kpz.Profile.LimitComparison

/-!
# Compact approximants at a prescribed scale

A sharper spatial radius and a matching error up to logarithms suffice
both for the resolution argument and for the modulus of the final profile.
The exponent of the finite-time convergence can be arbitrarily small.
Once it is known, choose a smaller positive approximation exponent.
-/
noncomputable section
open Real Matrix MeasureTheory Filter Set
open scoped Topology
namespace Kpz.Profile

open Kpz.Fibre Kpz.Setting Kpz.Rows Kpz.Transport
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ} {G : ℝ → ℝ}

/-- Bounds before dividing by the squared dispersion. At almost every
momentum the same local tracial vector approximates the charge. -/
def CompactApproximation (q : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1/100 → ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℝ in atTop,
    ∃ (n : ℕ) (B : Hs d), 0 < n ∧ (n:ℝ) ≤ C*log (2*N)^3*N^(2+α) ∧
      B ∈ HL (Iv (-(n:ℤ)) (2*n+1)) ∧
      (∀ᵐ k : ℝ, |localAmplitude q B k| ≤ 2) ∧
      (∀ᵐ k : ℝ, |k| ≤ N^(-2+1/10:ℝ) →
        |chargeCos q k (N^3) - localAmplitude q B k| ≤
          C*log (2*N)^7 * Dk k^2 * N^(4-α) + C * N^(-100:ℝ))

private lemma length_absorption {α C : ℝ} (ha : 0 < α) :
    ∀ᶠ N : ℝ in atTop,
      log (2*N)^7 ≤ N^(α/2) ∧ C*log (2*N)^3*N^(2+α) ≤ N^(2+16*α) := by
  have hl : ∀ᶠ N : ℝ in atTop, log (2*N)^7 ≤ N^(α/2) := by
    simpa only [show 2*α/4 = α/2 by ring] using logarithm_absorption 7 (by positivity : 0 < 2*α)
  have hl' : ∀ᶠ N : ℝ in atTop, log (2*N)^3 ≤ N^(α/2) := by
    simpa only [show 2*α/4 = α/2 by ring] using logarithm_absorption 3 (by positivity : 0 < 2*α)
  filter_upwards [hl,hl', eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by positivity : 0 < α/2)).eventually_ge_atTop C] with N he he' hn hc
  have hN := zero_lt_one.trans_le hn
  have hh := log_nonneg (show 1 ≤ 2*N by linarith)
  refine ⟨he,?_⟩
  calc
    _ ≤ N^(α/2)*N^(α/2)*N^(2+α) := by gcongr
    _ ≤ _ := by
      rw [← Real.rpow_add hN, ← Real.rpow_add hN]
      exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)

theorem CompactApproximation.localApproximation (h : CompactApproximation q) :
    LocalApproximation q := by
  intro α ha ha'
  obtain ⟨C,hC,hr⟩ := h α ha ha'
  refine ⟨C,hC,?_⟩
  filter_upwards [hr,length_absorption (C := C) ha, eventually_gt_atTop (0:ℝ)]
    with N hrN hl hN
  obtain ⟨n,B,hn,hb,hB,hu,he⟩ := hrN
  refine ⟨n,B,hn,hb.trans hl.2,hB,hu,?_⟩
  filter_upwards [he] with k hk hp
  apply (hk hp).trans
  apply add_le_add_left
  calc
    _ ≤ C*N^(α/2)*Dk k^2*N^(4-α) := by gcongr; exact hl.1
    _ = _ := by
      rw [show 4-α/2 = α/2+(4-α) by ring,Real.rpow_add hN (α/2) (4-α)]
      ring

/-- A finite wave of logarithmically enlarged radius that approximates
the full physical wave uniformly on the real momentum axis. -/
theorem CompactApproximation.finite_wave (h : CompactApproximation q) (hd : 2 ≤ d)
    (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0) {α : ℝ} (ha : 0 < α) (ha' : α < 1/200) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℝ in atTop,
      ∃ g : ℝ → ℝ, FiniteWave g (C*log (2*N)^3*N^α) ∧
        ∀ p, |wave q N p - g p| ≤ C*log (2*N)^7*N^(-α) := by
  obtain ⟨C,hC,hr⟩ := h α ha (by linarith)
  refine ⟨36+3*C,by positivity,?_⟩
  filter_upwards [hr,length_absorption (C := C) ha, eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (exp 1)] with N hrN hl hn hexp
  obtain ⟨n,B,hb,hnN,hB,hu,he⟩ := hrN
  have hN := zero_lt_one.trans_le hn
  have hlog : 1 ≤ log (2*N) := (le_log_iff_exp_le (by positivity)).mpr (by linarith)
  have hlog' := zero_lt_one.trans_le hlog
  have hlog₇ := one_le_pow₀ hlog (n := 7)
  have hγ : 2*α/2 = α := by ring
  have he' : ∀ᵐ k : ℝ, |k| ≤ N^(-2+1/10:ℝ) →
      |chargeCos q k (N^3) - localAmplitude q B k| ≤
        C*log (2*N)^7 * Dk k^2 * N^(4-2*α/2) + C*log (2*N)^7 * N^(-100:ℝ) := by
    rw [hγ]
    filter_upwards [he] with k hk hp
    exact (hk hp).trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC.le hlog₇) (by positivity)) _)
  obtain ⟨u,hb',he''⟩ := local_polynomial_at hd hH h0 htr hN hB hu he'
  have hm : (n:ℝ) ≤ N^(2+16*(2*α)) := (hnN.trans hl.2).trans
    (Real.rpow_le_rpow_of_exponent_le hn (by linarith))
  obtain ⟨g,hg,hid,herr,_⟩ := resolved_quotient hd hH h0 htr hn (by linarith : 2*α < 1/100)
    (by positivity : 0 < C*log (2*N)^7) hb hm hb' he''
  refine ⟨g,⟨hg.continuous,n,u,(N^2)⁻¹,by positivity,?_,hb',?_⟩,?_⟩
  · rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    apply hnN.trans
    rw [Real.rpow_add hN,Real.rpow_ofNat]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith : C ≤ 36+3*C) (by positivity : 0 ≤ log (2*N)^3))
      (by positivity : 0 ≤ N^2*N^α)).trans_eq (by ring)
  · intro p
    rw [inv_mul_eq_div]
    exact hid p
  · intro p
    rw [hγ] at herr
    exact (herr p).trans (mul_le_mul_of_nonneg_right (by linarith only [hlog₇]) (by positivity))

theorem FiniteWave.increase {f : ℝ → ℝ} {R S : ℝ} (h : FiniteWave f R) (hr : R ≤ S) :
    FiniteWave f S := by
  obtain ⟨hf,n,u,a,ha,hn,hb,he⟩ := h
  exact ⟨hf,n,u,a,ha,hn.trans hr,hb,he⟩

lemma dyadic_of_eventual {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (hb : ∀ p, |G p| ≤ B)
    (h : ∀ᶠ j in atTop, ∃ g, FiniteWave g (waveRadius A j) ∧
      ∀ p, |G p - g p| ≤ waveError A j) : DyadicResolution G := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 h
  let C := 1 + A + B * 2^m
  have hC : 1 ≤ C := by unfold C; linarith [show 0 < B * 2^m by positivity]
  have hc : A ≤ C := by unfold C; linarith [show 0 < B * 2^m by positivity]
  have hp := zero_lt_one.trans_le hC
  refine ⟨C,hC,fun j => ?_⟩
  rcases le_total m j with hj|hj
  · obtain ⟨g,hg,he⟩ := hm j hj
    exact ⟨g,hg.increase (by unfold waveRadius; gcongr),fun p =>
      (he p).trans (by unfold waveError; gcongr)⟩
  · refine ⟨fun _ => 0,⟨continuous_const,0,fun _ => 0,1,zero_lt_one,?_,?_,?_⟩,?_⟩
    · simp only [Nat.cast_zero,zero_mul,waveRadius]
      positivity
    · simp [cosinePolynomial]
    · simp [cosinePolynomial]
    · intro p
      rw [sub_zero,waveError]
      apply (hb p).trans
      rw [le_div_iff₀ (by positivity)]
      calc
        _ ≤ B*2^m := by gcongr; norm_num
        _ ≤ C := by unfold C; linarith
        _ ≤ _ := le_mul_of_one_le_right hp.le (one_le_pow₀ (by simp))

theorem CompactApproximation.dyadic (h : CompactApproximation q) (hd : 2 ≤ d)
    (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0) (hg : StrongLimit q G) :
    DyadicResolution G := by
  obtain ⟨c,D,hc,hD,hs⟩ := hg.rate
  obtain ⟨α,ha,hα⟩ := exists_between (show (0:ℝ) < min c (1/200) by positivity)
  obtain ⟨C,hC,hr⟩ := h.finite_wave hd hH h0 htr ha (lt_min_iff.mp hα).2
  obtain ⟨B,hB,hb⟩ := hg.bounded hd hH h0 htr
  let L := log 2 * (1+α⁻¹)
  have hl : 0 < L := by
    have hlog : 0 < log 2 := log_pos (by norm_num)
    unfold L
    positivity
  let A := D+C*(L^3 + L^7)
  have hA : 0 < A := by unfold A; positivity
  apply dyadic_of_eventual hA (by linarith : 0 < B)
    (fun p => by rw [abs_of_nonneg (hg.nonneg p)]; exact hb p)
  let N := fun j : ℕ => ((2:ℝ)^j)^α⁻¹
  have ht : Tendsto N atTop atTop := (tendsto_rpow_atTop (inv_pos.mpr ha)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  filter_upwards [ht.eventually hs,ht.eventually hr,ht.eventually_ge_atTop 1] with j he hj hn
  obtain ⟨g,hg',he'⟩ := hj
  have hN := zero_lt_one.trans_le hn
  have hp : (N j)^α = 2^j := by
    unfold N
    rw [← Real.rpow_mul (by positivity),inv_mul_cancel₀ ha.ne',Real.rpow_one]
  have hlog : log (2*N j) ≤ L*((j:ℝ)+1) := by
    unfold N L
    rw [log_mul (by norm_num) (by positivity),log_rpow (by positivity),log_pow]
    have hl' : 0 < log 2 := log_pos (by norm_num)
    linarith only [show 0 ≤ log 2*α⁻¹ by positivity, show 0 ≤ (j:ℝ)*log 2 by positivity]
  have hu : C*log (2*N j)^3 ≤ C*L^3*((j:ℝ)+1)^3 := by
    rw [mul_assoc,← mul_pow]
    have : 0 ≤ log (2*N j) := log_nonneg (by linarith)
    gcongr
  have hu' : C*log (2*N j)^7 ≤ C*L^7*((j:ℝ)+1)^7 := by
    rw [mul_assoc,← mul_pow]
    have : 0 ≤ log (2*N j) := log_nonneg (by linarith)
    gcongr
  refine ⟨g,hg'.increase ?_,fun p => ?_⟩
  · rw [hp,waveRadius, mul_right_comm A]
    exact mul_le_mul_of_nonneg_right (hu.trans
      (mul_le_mul_of_nonneg_right (by unfold A; linarith [show 0 ≤ C*L^7 by positivity]) (by positivity))) (by positivity)
  · have hv := (he p).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg (lt_min_iff.mp hα).1.le)) hD.le)
    rw [abs_sub_comm] at hv
    refine (abs_sub_le _ _ _).trans ((add_le_add hv (he' p)).trans ?_)
    rw [← add_mul, Real.rpow_neg hN.le, hp,waveError,div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold A
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right hD.le (one_le_pow₀ (by simp)))
      (hu'.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hC.le) (by positivity)))

/-- The limiting quotient is almost Lipschitz, with the degree of the
logarithmic correction independent of the finite-list comparison rate. -/
theorem CompactApproximation.modulus (h : CompactApproximation q) (hd : 2 ≤ d)
    (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0) (hg : StrongLimit q G) :
    ∃ L : ℝ, 0 < L ∧ ∀ p y : ℝ, |p-y| ≤ 1 →
      |G p - G y| ≤ L*|p-y| * (1+log |p-y|⁻¹)^11 := by
  obtain ⟨B,hB,hb⟩ := hg.bounded hd hH h0 htr
  exact (h.dyadic hd hH h0 htr hg).modulus (by linarith : 1 ≤ B) fun p => by
    rw [abs_of_nonneg (hg.nonneg p)]
    exact hb p

end Kpz.Profile
