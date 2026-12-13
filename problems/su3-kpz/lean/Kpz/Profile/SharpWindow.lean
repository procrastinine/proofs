import Kpz.Profile.WaveMoments
import Kpz.Transport.PositiveFraction
import Kpz.Transport.MomentumLayer

/-!
# A current bound with the critical power

The uniform bound on the divided charge wave controls the mass
of a current interval about zero, including momentum zero itself.
Only an upper bound on the quotient is used. There is no need to
identify the profile or to differentiate the limiting wave.
-/
noncomputable section
open Real Matrix MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Kpz.Profile
open Kpz.Setting Kpz.Rows Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ} {G : ℝ → ℝ}

/-- The estimate on physical waves needed for the upper bound. -/
def BoundedWaves (q : Matrix (Fin d) (Fin d) ℂ) (A : ℝ) : Prop :=
  ∀ᶠ N : ℝ in atTop, ∀ p : ℝ, wave q N p ≤ A

lemma StrongLimit.bounded_waves (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (ht : trace q = 0) : ∃ A > 0, BoundedWaves q A := by
  obtain ⟨B,hB,hg⟩ := h.bounded hd hH h0 ht
  obtain ⟨c,C,hc,hC,hw⟩ := h.rate
  refine ⟨B+C,by linarith,?_⟩
  unfold BoundedWaves
  filter_upwards [hw,eventually_ge_atTop (1:ℝ)] with N hN hn p
  have hs := Real.rpow_le_one_of_one_le_of_nonpos hn (neg_nonpos.mpr hc.le)
  linarith [hg p,(abs_le.mp (hN p)).2,mul_le_mul_of_nonneg_left hs hC.le]

lemma current_periodic (q : Matrix (Fin d) (Fin d) ℂ) :
    Function.Periodic (Ik q) (2*π) := by
  have hp (k : ℝ) (m : ℤ) : Setting.ph (k+2*π) m = Setting.ph k m := by
    unfold Setting.ph
    rw [show -(Complex.I * ((k+2*π:ℝ):ℂ) * m) = -(Complex.I * k * m) +
        ((-m:ℤ):ℂ) * (2*π*Complex.I) by push_cast; ring,
      Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
  intro k
  simp only [Ik,Bond.Ik,Bond.muB,Bond.phi,hp]

lemma current_in_zone (q : Matrix (Fin d) (Fin d) ℂ) (k : ℝ) :
    ∃ z : ℝ, |z| ≤ π ∧ Ik q z = Ik q k := by
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico (by positivity : 0 < 2*π) k (-π)
  refine ⟨k - m • (2*π), abs_le.mpr ⟨hm.1,?_⟩,?_⟩
  · linarith [hm.2]
  · rw [sub_eq_add_neg,← neg_smul]
    exact (current_periodic q).zsmul (-m) k

lemma kernel_controls_mass (μ : Measure ℝ) [IsFiniteMeasure μ] {t v : ℝ}
    (ht : 0 < t) (htv : v*t ≤ 1) :
    11/12 * t^2 * psi μ v ≤ ∫ w, kernT t w ∂μ := by
  have hi : Integrable (kernT t) μ :=
    (integrable_const (t^2)).mono' (measurable_kernT t).aestronglyMeasurable
      (.of_forall fun w => by rw [Real.norm_of_nonneg (kernT_nonneg _ _)]; exact kernT_le _ _)
  calc
    _ = ∫ _ in Icc (-v) v, 11/12 * t^2 ∂μ := by
      rw [setIntegral_const, smul_eq_mul,mul_comm]; rfl
    _ ≤ ∫ w in Icc (-v) v, kernT t w ∂μ := by
      apply setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn measurableSet_Icc
      intro w hw
      by_cases hn : w = 0
      · simp [kernT,hn]; nlinarith [sq_nonneg t]
      rw [kernT,ite_eq_right hn,le_div_iff₀ (sq_pos_of_ne_zero hn)]
      have hh : |w*t| ≤ 1 := by
        rw [abs_mul,abs_of_pos ht]
        exact (mul_le_mul_of_nonneg_right (abs_le.mpr hw) ht.le).trans htv
      nlinarith only [cosine_quadratic_lower hh]
    _ ≤ _ := setIntegral_le_integral hi (.of_forall (kernT_nonneg _))

lemma window_of_wave {A N : ℝ} (hN : 0 < N) (ha : 0 ≤ A)
    (hw : ∀ p, wave q N p ≤ A) (k : ℝ) :
    psi (Ik q k) (N^3)⁻¹ ≤ 3*A / N^2 := by
  obtain ⟨z,hz,he⟩ := current_in_zone q k
  have hv := hw (z*N^2)
  have hnp : (z*N^2)/N^2 = z := mul_div_cancel_right₀ _ (by positivity)
  rw [wave,ite_eq_left (by rw [abs_mul,abs_of_nonneg (sq_nonneg N)]; gcongr),currentWave,
    hnp,he,div_le_iff₀ (by positivity)] at hv
  have hl := kernel_controls_mass (Ik q k) (pow_pos hN 3) (inv_mul_cancel₀ (by positivity)).le
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_left _ (by positivity : 0 < N^4)
  linarith only [hl,hv,mul_nonneg ha (show 0 ≤ N^4 by positivity)]


/-- The sharp current endpoint for a normalized one-site probe. -/
def CurrentUpper (q : Matrix (Fin d) (Fin d) ℂ) (C : ℝ) : Prop :=
  ∀ k v : ℝ, 0 < v → psi (Ik q k) v ≤ C * v ^ (2/3:ℝ)

lemma current_total (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (k v : ℝ) :
    psi (Ik q k) v ≤ 2 := by
  have hu := Ik_univ hH h0 ht k
  have hh : Ik q k (Icc (-v) v) ≤ 2 :=
    (measure_mono (subset_univ _)).trans_eq hu
  simpa [psi] using ENNReal.toReal_mono (by norm_num) hh

/-- In the fundamental chain a uniform bound on the rescaled charge
quotient is sufficient for the sharp current estimate at every real
momentum. The constant is independent of momentum and frequency. -/
theorem BoundedWaves.current_upper {A : ℝ} (hw : BoundedWaves q A) (ha : 0 ≤ A)
    (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) :
    ∃ C > 0, CurrentUpper q C := by
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp hw
  let C := 3*A + 2*N₀^2 + 1
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C,hc,fun k v hv => ?_⟩
  let N := (v^(1/3:ℝ))⁻¹
  have hN : 0 < N := by unfold N; positivity
  have hv₃ : (N^3)⁻¹ = v := by
    unfold N
    rw [inv_pow,inv_inv, ← Real.rpow_mul_natCast hv.le]
    norm_num
  have hv₂ : v^(2/3:ℝ) = (N^2)⁻¹ := by
    unfold N
    rw [inv_pow,inv_inv,← Real.rpow_mul_natCast hv.le]
    norm_num
  rw [hv₂,← div_eq_mul_inv]
  rcases le_total N₀ N with h|h
  · have he := window_of_wave hN ha (hN₀ N h) k
    rw [hv₃] at he
    exact he.trans (div_le_div_of_nonneg_right (by unfold C; nlinarith [sq_nonneg N₀])
      (sq_nonneg _))
  · refine (current_total hH h0 ht k v).trans ((le_div_iff₀ (by positivity)).mpr ?_)
    unfold C
    nlinarith [pow_le_pow_left₀ hN.le h 2]

theorem StrongLimit.current_upper (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (ht : trace q = 0) : ∃ C > 0, CurrentUpper q C := by
  obtain ⟨A,ha,hb⟩ := h.bounded_waves hd hH h0 ht
  exact hb.current_upper ha.le hH h0 ht


end Kpz.Profile
