import Kpz.Transport.MomentumCurrent
import Kpz.Transport.TimeAverage

/-! Instantaneous and time-averaged relaxation before the three-halves time. -/
noncomputable section
open Matrix Real MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Kpz.Transport

open Kpz.Fibre Kpz.Setting Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

/-- Fourier departure of the physical charge correlation. -/
def departure (q : Matrix (Fin d) (Fin d) ℂ) (k t : ℝ) : ℝ :=
  1 - ∑' x : ℤ, Real.cos (k*x)*ct q t x

/-- Time average of the Fourier departure. -/
def averageDeparture (q : Matrix (Fin d) (Fin d) ℂ) (k T : ℝ) : ℝ :=
  (∫ t in Ioc 0 T, departure q k t) / T

lemma continuous_departure (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0) (k : ℝ) :
    Continuous (departure q k) := by
  have h : departure q k = fun t => 1 - (charFun (Sk q k) t).re := by
    funext t; simp [departure, charFun_Sk_eq hH h0 htr]
  rw [h]; exact continuous_const.sub (Complex.continuous_re.comp continuous_charFun)

private lemma departure_kernel {c : Consts} (X : Chain c (Kf d))
    (hI : X.I = Ik q) (hct : X.ct = ct q) (k t : ℝ) :
    departure q k t = Dk k^2/2 * ∫ ω, kernT t ω ∂(Ik q k) := by
  simpa only [Ckt, hI, hct, departure] using X.one_sub_Ckt_eq_kern k t

private lemma kernel_integrable' (k t : ℝ) : Integrable (kernT t) (Ik q k) :=
  (integrable_const (t^2)).mono' (measurable_kernT t).aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (kernT_nonneg _ _)]; exact kernT_le _ _)

private lemma kernel_low (L : ℝ) (k : ℝ) :
    11/12 * exp L^2 * psi (Ik q k) (exp (-L)) ≤ ∫ ω, kernT (exp L) ω ∂(Ik q k) := by
  let B := Icc (-exp (-L)) (exp (-L))
  have hint := kernel_integrable' (q:=q) k (exp L)
  calc _ = ∫ _ in B, 11/12 * exp L^2 ∂(Ik q k) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
       _ ≤ ∫ ω in B, kernT (exp L) ω ∂(Ik q k) :=
            setIntegral_mono_on (integrable_const _).integrableOn hint.integrableOn measurableSet_Icc
              fun ω hω => by
                by_cases hω0 : ω = 0
                · simp [kernT, hω0]; nlinarith [sq_nonneg (exp L)]
                rw [kernT, if_neg hω0, le_div_iff₀ (sq_pos_of_ne_zero hω0)]
                have ht : |ω*exp L| ≤ 1 := by
                  rw [abs_mul, abs_of_pos (exp_pos _)]
                  have hx := mul_le_mul_of_nonneg_right (abs_le.mpr hω) (exp_pos L).le
                  rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hx
                nlinarith only [cosine_quadratic_lower ht]
       _ ≤ _ := setIntegral_le_integral hint (ae_of_all _ (kernT_nonneg _))

/-- The pointwise lower bound and a uniform upper bound up to the observation time.
The upper bound also covers short times outside the large-time formulas. -/
theorem momentum_early_envelope (hd : 2 ≤ d) :
    ∃ a C : ℝ, 0 < a ∧ 1 ≤ C ∧
    ∀ (q : Matrix (Fin d) (Fin d) ℂ), qᴴ = q → q ≠ 0 → trace q = 0 →
      ∀ k L : ℝ, 1 ≤ L →
      (Window d C k L → a*Dk k^2*exp (4/3*L-2*C*Phi L) ≤ departure q k (exp L)) ∧
      (∀ t, 0 ≤ t → t ≤ exp L → 0 ≤ departure q k t ∧
        departure q k t ≤ C*Dk k^2*exp (4/3*L+C*Phi L)) := by
  obtain ⟨a,A,ha,hA,_,hcur⟩ := momentum_current_two_sided hd
  obtain ⟨c,_,hX⟩ := exists_concrete_chain hd
  obtain ⟨B,hB,hdep⟩ := departure_upper c
  let C := max A (max B (exp 2))
  have hAC : A ≤ C := le_max_left _ _
  have hBC : B ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have heC : exp 2 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hCp := zero_lt_one.trans_le (hA.trans hAC)
  refine ⟨11/24*a,C,by positivity,hA.trans hAC,?_⟩
  intro q hH h0 htr k L hL
  obtain ⟨X,hI,hS,hct⟩ := hX q hH h0 htr
  have hPhi := Phi_nonneg L
  constructor
  · intro hwin
    have hl := (hcur q hH h0 htr k L hL
      (window_antitone (zero_lt_one.trans_le hA).le hAC hwin)).1
    rw [departure_kernel X hI hct]
    have hk := kernel_low (q:=q) L k
    calc _ ≤ Dk k^2/2 * (11/12 * exp L^2 * (a*exp (-(2/3)*L-2*A*Phi L))) := by
             have he : 4/3*L-2*C*Phi L ≤ 4/3*L-2*A*Phi L :=
               by nlinarith [mul_le_mul_of_nonneg_right hAC hPhi]
             apply le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity))
             apply le_of_eq
             rw [← Real.exp_nat_mul, show 4/3*L-2*A*Phi L = (2:ℝ)*L + (-(2/3)*L-2*A*Phi L) by ring,
               Real.exp_add]; push_cast; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left
           ((mul_le_mul_of_nonneg_left hl (by positivity)).trans hk) (by positivity)
  intro t ht htL
  have hker := departure_kernel X hI hct k t
  constructor
  · rw [hker]; exact mul_nonneg (by positivity) (integral_nonneg (kernT_nonneg t))
  by_cases het : exp 1 ≤ t
  · have ht0 := (exp_pos 1).trans_le het
    have hs : 1 ≤ log t := (Real.le_log_iff_exp_le ht0).mpr het
    have hsL : log t ≤ L := (Real.log_le_iff_le_exp ht0).mpr htL
    have h := hdep _ X k (log t) hs
    rw [← one_sub_Ckt_eq] at h
    simp only [Ckt, hct, Real.exp_log ht0] at h
    apply h.trans
    apply mul_le_mul (mul_le_mul_of_nonneg_right hBC (sq_nonneg _)) _ (exp_pos _).le (by positivity)
    apply Real.exp_le_exp.mpr
    have hp := mul_le_mul hBC (Phi_mono (by linarith) hsL) (Phi_nonneg _) hCp.le
    linarith
  · have hμ := Ik_univ hH h0 htr k
    have hr : ∫ ω, kernT t ω ∂(Ik q k) ≤ 2*t^2 := by
      calc _ ≤ ∫ _ : ℝ, t^2 ∂(Ik q k) :=
               integral_mono (kernel_integrable' k t) (integrable_const _) (kernT_le t)
           _ = _ := by simp [measureReal_def, hμ]
    have ht2 : t^2 ≤ exp 2 := by
      have H := pow_le_pow_left₀ ht (le_of_not_ge het) 2
      rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at H
    have hq := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ Dk k^2/2)
    have htC := mul_le_mul_of_nonneg_left (ht2.trans heC) (sq_nonneg (Dk k))
    have he : 1 ≤ exp (4/3*L+C*Phi L) := Real.one_le_exp (by nlinarith [mul_nonneg hCp.le hPhi])
    have hf := mul_le_mul_of_nonneg_left he (show 0 ≤ C*Dk k^2 by positivity)
    rw [mul_one] at hf
    rw [hker]; nlinarith only [hq,htC,hf]

/-- Bounds for the instantaneous and averaged departures at `T = exp L`.
The averaged lower bound uses the second half of the observation interval. -/
theorem momentum_early_relaxation (hd : 2 ≤ d) :
    ∃ a b C : ℝ, 0 < a ∧ 0 < b ∧ 1 ≤ C ∧
    ∀ (q : Matrix (Fin d) (Fin d) ℂ), qᴴ = q → q ≠ 0 → trace q = 0 →
      ∀ k L : ℝ, 1 ≤ L → Window d C k L →
      (a*Dk k^2*exp (4/3*L-2*C*Phi L) ≤ departure q k (exp L) ∧
        departure q k (exp L) ≤ C*Dk k^2*exp (4/3*L+C*Phi L)) ∧
      (1 + log 2 ≤ L →
        b*Dk k^2*exp (4/3*L-2*C*Phi L) ≤ averageDeparture q k (exp L) ∧
        averageDeparture q k (exp L) ≤ C*Dk k^2*exp (4/3*L+C*Phi L)) := by
  obtain ⟨a,C,ha,hC,H⟩ := momentum_early_envelope hd
  let b := a*exp (-(4/3)*log 2)/2
  have hCp := zero_lt_one.trans_le hC
  refine ⟨a,b,C,ha,by dsimp [b]; positivity,hC,?_⟩
  intro q hH h0 htr k L hL hwin
  have e := H q hH h0 htr k L hL
  refine ⟨⟨e.1 hwin, (e.2 _ (exp_pos _).le le_rfl).2⟩, ?_⟩
  intro hL'
  let T := exp L
  have hT : 0 < T := exp_pos _
  let lo := a*Dk k^2*exp (4/3*(L-log 2)-2*C*Phi L)
  let hi := C*Dk k^2*exp (4/3*L+C*Phi L)
  have hhalf : exp (L-log 2) = T/2 := by rw [Real.exp_sub, Real.exp_log (by norm_num)]
  have hlow (t : ℝ) (ht : t ∈ Ioc (T/2) T) : lo ≤ departure q k t := by
    have ht0 := (half_pos hT).trans ht.1
    have hl := (Real.le_log_iff_exp_le ht0).mpr (hhalf ▸ ht.1.le)
    have hu := (Real.log_le_iff_le_exp ht0).mpr ht.2
    have hl1 : 1 ≤ log t := by linarith
    have H' := (H q hH h0 htr k (log t) hl1).1 (window_mono hCp.le (by linarith) hu hwin)
    rw [Real.exp_log ht0] at H'
    apply le_trans _ H'
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have hphi := mul_le_mul_of_nonneg_left (Phi_mono (by linarith) hu) hCp.le
    linarith
  have hi0 := (continuous_departure hH h0 htr k).integrableOn_Icc (μ:=volume) (a:=0) (b:=T)
  have hint := hi0.mono_set Ioc_subset_Icc_self
  have hss : Ioc (T/2) T ⊆ Ioc 0 T := Ioc_subset_Ioc_left (half_pos hT).le
  have hvol : ∫ _ : ℝ in Ioc 0 T, hi = T*hi := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc, sub_zero, max_eq_left hT.le]
  have hvol' : ∫ _ : ℝ in Ioc (T/2) T, lo = (T/2)*lo := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc, max_eq_left (by linarith)]; ring
  have hupper : ∫ t in Ioc 0 T, departure q k t ≤ T*hi := by
    rw [← hvol]; exact setIntegral_mono_on hint (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc
      (fun t ht => (e.2 t ht.1.le ht.2).2)
  have hnon : 0 ≤ᵐ[volume.restrict (Ioc 0 T)] departure q k :=
    (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun t ht => (e.2 t ht.1.le ht.2).1)
  have htotal : ∫ t in Ioc (T/2) T, departure q k t ≤ ∫ t in Ioc 0 T, departure q k t := by
    have h := setIntegral_le_integral (μ := volume.restrict (Ioc 0 T)) (s := Ioc (T/2) T) hint hnon
    rwa [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hss] at h
  have hlower : T/2*lo ≤ ∫ t in Ioc 0 T, departure q k t := by
    rw [← hvol']
    exact (setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne) (hint.mono_set hss) measurableSet_Ioc
      hlow).trans htotal
  change _ ≤ (∫ t in Ioc 0 T, departure q k t) / T ∧ (∫ t in Ioc 0 T, departure q k t) / T ≤ hi
  constructor
  · rw [le_div_iff₀ hT]
    apply le_trans _ hlower
    apply le_of_eq
    dsimp [lo,b]
    rw [show 4/3*(L-log 2)-2*C*Phi L = -(4/3)*log 2 + (4/3*L-2*C*Phi L) by ring, Real.exp_add]
    ring
  · exact (div_le_iff₀ hT).mpr (by simpa only [mul_comm hi T] using hupper)

end Kpz.Transport
