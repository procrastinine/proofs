import Kpz.Transport.MomentumCurrent

/-! Charge spectral weight in the frequency tail above the three-halves scale. -/
noncomputable section
open Matrix Real MeasureTheory Set
open scoped ENNReal
namespace Kpz.Transport

open Kpz.Fibre Kpz.Rows Kpz.Setting
variable {d : ℕ} [NeZero d]

private lemma annulus_ward {I S : Measure ℝ} [IsFiniteMeasure S] [IsFiniteMeasure I]
    {D h v : ℝ} (hw : S.withDensity (fun ω => ENNReal.ofReal (ω^2)) = ENNReal.ofReal (D^2) • I)
    (hI : I univ = 2) (hv : 0 ≤ v) (hhv : h ≤ v) :
    D^2 * (psi I v - psi I h) ≤ v^2 * S.real {ω | h ≤ |ω|} := by
  let B := Icc (-v) v \ Icc (-h) h
  have hB : MeasurableSet B := measurableSet_Icc.diff measurableSet_Icc
  have hs : Icc (-h) h ⊆ Icc (-v) v := Icc_subset_Icc (by linarith) hhv
  have hm : I.real B = psi I v - psi I h := measureReal_sdiff hs measurableSet_Icc
  have hsub : B ⊆ {ω | h ≤ |ω|} := by
    intro ω hω; change h ≤ |ω|; by_contra! hn
    exact hω.2 ⟨by linarith [(abs_lt.mp hn).1], (abs_lt.mp hn).2.le⟩
  rw [← hm, measureReal_def, ← setIntegral_sq_of_ward hw B hB]
  calc ∫ ω in B, ω^2 ∂S ≤ ∫ _ in B, v^2 ∂S :=
         setIntegral_mono_on (integrable_sq_of_ward hI hw).integrableOn
           (integrable_const _).integrableOn hB (fun ω hω => by
             have h := abs_le.mpr hω.1
             simpa using pow_le_pow_left₀ (abs_nonneg ω) h 2)
    _ = v^2*S.real B := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg _)

private lemma charge_tail_upper {S : Measure ℝ} [IsFiniteMeasure S] {h : ℝ} (hh : 0 < h)
    (hint : Integrable (fun ω : ℝ => |ω|) S) :
    h*S.real {ω | h ≤ |ω|} ≤ ∫ ω in {ω | h ≤ |ω|}, |ω| ∂S := by
  let B := {ω : ℝ | h ≤ |ω|}
  have hB : MeasurableSet B := measurableSet_le measurable_const continuous_abs.measurable
  calc _ = ∫ _ in B, h ∂S := by rw [setIntegral_const, smul_eq_mul, mul_comm]
       _ ≤ _ := setIntegral_mono_on (integrable_const _).integrableOn hint.integrableOn hB fun _ h => h

/-- Two-sided spectral charge tails, uniformly in the observable and momentum. -/
theorem momentum_charge_two_sided (hd : 2 ≤ d) :
    ∃ b C L₀ : ℝ, 0 < b ∧ 1 ≤ C ∧ 1 ≤ L₀ ∧
    ∀ (q : Matrix (Fin d) (Fin d) ℂ), qᴴ = q → q ≠ 0 → trace q = 0 →
      ∀ k L : ℝ, L₀ ≤ L → Window d C k L →
        b * Dk k^2 * exp (4/3*L-9*C*Phi L) ≤ (Sk q k).real {ω | exp (-L) ≤ |ω|} ∧
        (Sk q k).real {ω | exp (-L) ≤ |ω|} ≤ C * Dk k^2 * exp (4/3*L+C*Phi L) := by
  obtain ⟨a,A,ha,hA,haA,hcur⟩ := momentum_current_two_sided hd
  obtain ⟨c,_,hX⟩ := exists_concrete_chain hd
  obtain ⟨B,hB,htail⟩ := first_tail c
  let C := max A B
  have hAC : A ≤ C := le_max_left _ _
  have hBC : B ≤ C := le_max_right _ _
  have hA0 := zero_lt_one.trans_le hA
  have hC := hA.trans hAC
  let m := 3/2*log (2*A/a)
  have hm : 0 ≤ m := by
    apply mul_nonneg (by norm_num)
    exact Real.log_nonneg ((le_div_iff₀ ha).mpr (by linarith))
  obtain ⟨L₁, hsmall⟩ := Phi_little_o (show 0 < 1/(9*A) by positivity)
  let L₀ := max L₁ (2*(m+1))
  have hL₀ : 1 ≤ L₀ := by dsimp [L₀]; linarith [le_max_right L₁ (2*(m+1))]
  refine ⟨exp (-2*m), C, L₀, exp_pos _, hC, hL₀, ?_⟩
  intro q hH h0 htr k L hL hwin
  have hL1 := hL₀.trans hL
  have hΦ := Phi_nonneg L
  let p := m + 9/2*A*Phi L
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hL' : 1 ≤ L-p := by
    have h := hsmall L ((le_max_left _ _).trans hL)
    have h' := (le_max_right _ _).trans hL
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)] at h
    dsimp [p]; linarith
  have hwin' := window_antitone hA0.le hAC hwin
  have ht := hcur q hH h0 htr k L hL1 hwin'
  have hv := hcur q hH h0 htr k (L-p) hL'
    (window_mono hA0.le (by linarith) (by linarith) hwin')
  have hPhi := Phi_mono (by linarith : 0 ≤ L-p) (by linarith : L-p ≤ L)
  have hfactor : a * exp (2/3*m) = 2*A := by
    dsimp [m]; rw [show (2:ℝ)/3*(3/2*log (2*A/a)) = log (2*A/a) by ring,
      Real.exp_log (by positivity)]; field_simp
  have heq : a*exp (-(2/3)*(L-p)-2*A*Phi L) = 2*(A*exp (-(2/3)*L+A*Phi L)) := by
    rw [show -(2/3)*(L-p)-2*A*Phi L = 2/3*m + (-(2/3)*L+A*Phi L) by dsimp [p]; ring,
      Real.exp_add, ← mul_assoc, hfactor]; ring
  have hbig : 2*(A*exp (-(2/3)*L+A*Phi L)) ≤ psi (Ik q k) (exp (-(L-p))) := by
    rw [← heq]; apply le_trans _ hv.1
    apply mul_le_mul_of_nonneg_left _ ha.le
    exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hPhi hA0.le])
  have hdiff : exp (-(2/3)*L) ≤ psi (Ik q k) (exp (-(L-p))) - psi (Ik q k) (exp (-L)) := by
    have he : exp (-(2/3)*L) ≤ exp (-(2/3)*L+A*Phi L) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hA0.le hΦ])
    nlinarith only [ht.2, hbig, he, mul_le_mul_of_nonneg_right hA (exp_pos (-(2/3)*L+A*Phi L)).le]
  have hw := Sk_ward hH h0 htr k
  have hi := Ik_univ hH h0 htr k
  have hb := annulus_ward hw hi (exp_pos (-(L-p))).le (Real.exp_le_exp.mpr (by linarith : -L ≤ -(L-p)))
  have hb' := (mul_le_mul_of_nonneg_left hdiff (sq_nonneg (Dk k))).trans hb
  have hlo : exp (-2*m)*Dk k^2*exp (4/3*L-9*A*Phi L) ≤ (Sk q k).real {ω | exp (-L) ≤ |ω|} := by
    apply le_of_mul_le_mul_left (a := exp (-(L-p))^2) _ (by positivity)
    apply le_trans _ hb'
    apply le_of_eq
    rw [← Real.exp_nat_mul]
    ring_nf
    simp only [← Real.exp_add, p]
    ring_nf
    rw [mul_comm (exp _) (Dk k ^ 2), mul_assoc, ← Real.exp_add]; congr 2 <;> ring
  constructor
  · apply le_trans _ hlo
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hAC hΦ])
  obtain ⟨X, _, hS, _⟩ := hX q hH h0 htr
  have hu := htail _ X k L hL1
  rw [hS] at hu
  have hu' := (charge_tail_upper (exp_pos (-L)) (integrable_abs_of_ward hi hw)).trans hu
  apply le_of_mul_le_mul_left (a := exp (-L)) _ (exp_pos _)
  apply hu'.trans
  have hc : B*Dk k^2 ≤ C*Dk k^2 := mul_le_mul_of_nonneg_right hBC (sq_nonneg _)
  calc B * Dk k^2 * exp (L/3+B*Phi L) ≤ C*Dk k^2*exp (L/3+C*Phi L) :=
          mul_le_mul hc (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hBC hΦ]))
            (exp_pos _).le (by positivity)
       _ = _ := by
          rw [show L/3+C*Phi L = -L+(4/3*L+C*Phi L) by ring, Real.exp_add]; ring

end Kpz.Transport
