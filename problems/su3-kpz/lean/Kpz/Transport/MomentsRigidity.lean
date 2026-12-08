import Kpz.Transport.MomentsExponent
import Kpz.Transport.MomentsLimit

noncomputable section
open Filter Set MeasureTheory Real Matrix
open scoped Topology ENNReal
namespace Kpz.Transport

open Kpz.Setting
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

def scaledFrequencyLaw (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) (z k : ℝ) :
    ProbabilityMeasure ℝ := (SkP hqH hq0 hq k).map (fun ω : ℝ => |ω| / (Dk k)^z)

theorem scaledFrequency_moment (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) {z k p : ℝ} :
    (∫ y : ℝ, |y|^p ∂(scaledFrequencyLaw hqH hq0 hq z k : Measure ℝ)) =
      freqMoment (Sk q k) p / (Dk k)^(z*p) := by
  change (∫ y : ℝ, |y|^p ∂(Sk q k).map (fun ω : ℝ => |ω|/(Dk k)^z)) = _
  rw [integral_map (by fun_prop) (show Measurable (fun y : ℝ => |y|^p) by fun_prop).aestronglyMeasurable]
  simp only [abs_div,abs_abs,abs_of_nonneg (Real.rpow_nonneg (Dk_nonneg k) z),Real.div_rpow (abs_nonneg _)
    (Real.rpow_nonneg (Dk_nonneg k) z),← Real.rpow_mul (Dk_nonneg k),integral_div,freqMoment]

end Kpz.Transport

namespace Kpz.LaxChain

open Kpz.Transport

variable {c : LConsts} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The law of `|ω|/D_k^z` under `S_k`. -/
def LChain.scaledLaw (X : LChain c H) (z k : ℝ) : ProbabilityMeasure ℝ :=
  ProbabilityMeasure.map (⟨X.S k, X.S_prob k⟩ : ProbabilityMeasure ℝ) (fun ω : ℝ => |ω| / (Dk k)^z)

theorem LChain.scaledLaw_moment (X : LChain c H) {z k p : ℝ} :
    (∫ y : ℝ, |y|^p ∂(X.scaledLaw z k : Measure ℝ)) = freqMoment (X.S k) p / (Dk k)^(z*p) := by
  change (∫ y : ℝ, |y|^p ∂(X.S k).map (fun ω : ℝ => |ω|/(Dk k)^z)) = _
  rw [integral_map (by fun_prop) (show Measurable (fun y : ℝ => |y|^p) by fun_prop).aestronglyMeasurable]
  simp only [abs_div,abs_abs,abs_of_nonneg (Real.rpow_nonneg (Dk_nonneg k) z),Real.div_rpow (abs_nonneg _)
    (Real.rpow_nonneg (Dk_nonneg k) z),← Real.rpow_mul (Dk_nonneg k),integral_div,freqMoment]

omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] in
/-- thm:freq-moments(iv), second claim, with the window `window A k`. -/
theorem freq_window_band (c : LConsts) : ∃ A : ℝ, 0 ≤ A ∧ ∀ a : ℝ, 0 < a → a < c.bL →
    ∀ᶠ k in 𝓝[≠] (0:ℝ), ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (X : LChain c H), (c.bL-a)/2*exp (-A*Phi (waveLog k)) ≤
       ((X.S k) {ω : ℝ | a*freqScale k < |ω| ∧ |ω| < Transport.window A k}).toReal := by
  obtain ⟨A,hA,T⟩ := freq_moments_iv_band c
  refine ⟨A,hA,fun a ha hab => ?_⟩
  obtain ⟨D₀,hD₀,hw⟩ := T a ha hab
  filter_upwards [eventually_Dk_small hD₀] with k hk
  intro H _ _ _ X
  have hwk := hw H X k hk.1 hk.2
  rw [sqrt_cube_mul_eq_window A hk.1.le, sqrt_cube_eq_freqScale hk.1.le,
    show Real.exp (-(A * Phi (Real.log (1 / Dk k)))) = exp (-A*Phi (waveLog k)) by rw [neg_mul]; rfl]
    at hwk
  exact hwk

theorem scaled_moment_diverges (c : LConsts) (M : ℕ → ℝ) (X : LChain c H) (hR : X.Regular M)
    {p z : ℝ} (hp : 0 < p) (hz : 3/2 < z) :
    Tendsto (fun k => ∫ y : ℝ, |y|^p ∂(X.scaledLaw z k : Measure ℝ)) (𝓝[≠] 0) atTop := by
  obtain ⟨A,hA,T⟩ := freq_window_band c
  have hb := c.bL_pos
  let a := c.bL/2
  let C := a^p*((c.bL-a)/2)
  have ha : 0 < a := half_pos hb
  have hab : a < c.bL := half_lt_self hb
  have hC : 0 < C := mul_pos (Real.rpow_pos_of_pos ha _) (half_pos (sub_pos.mpr hab))
  have hD := (tendsto_exp_growth (mul_pos (sub_pos.mpr hz) hp) A).comp waveLog_tendsto
  refine tendsto_atTop_mono' (f₁ := fun k => C*exp ((z-3/2)*p*waveLog k-A*Phi (waveLog k))) _ ?_ (hD.const_mul_atTop hC)
  filter_upwards [T a ha hab,eventually_Dk_pos] with k h hk
  haveI := X.S_prob k
  have hmass := h H X
  have hint := freq_moment_integrable c M hp X hR k
  have hu := lower_on_band (a := a*freqScale k) (w := Transport.window A k) (μ := X.S k)
    (mul_nonneg ha.le (Real.rpow_nonneg hk.le _)) hp.le hint
  have hh := (mul_le_mul_of_nonneg_left hmass (Real.rpow_nonneg (mul_nonneg ha.le (show 0 ≤ freqScale k from Real.rpow_nonneg hk.le _)) p)).trans hu
  rw [X.scaledLaw_moment,le_div_iff₀ (Real.rpow_pos_of_pos hk _)]
  apply le_trans _ hh
  rw [freqScale,Real.mul_rpow ha.le (Real.rpow_nonneg hk.le _), ← Real.rpow_mul hk.le, Dk_pow_exp hk, Dk_pow_exp hk]
  dsimp only [C]
  apply le_of_eq
  rw [show (z-3/2)*p*waveLog k-A*Phi (waveLog k) = -(3/2*p)*waveLog k + (-(A*Phi (waveLog k))+z*p*waveLog k) by ring]
  simp only [exp_add,neg_mul,exp_neg]
  field_simp

/-- cor:freq-tail(ii) along `k → 0`: `S_k{|ω| ≥ D_k^{3/2-δ}} → 0`. -/
theorem tail_decay_tendsto (X : LChain c H) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 3/2) :
    Tendsto (fun k => ((X.S k) {ω : ℝ | (Dk k)^(3/2-δ) ≤ |ω|}).toReal) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨D₀,hD₀,h⟩ := tail_decay c hδ hδ' (half_pos hε)
  filter_upwards [eventually_Dk_small hD₀] with k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  exact (h H X k hk.1 hk.2).trans_lt (half_lt_self hε)

theorem weak_positive_forces_ge (X : LChain c H)
    {z : ℝ} (hz : 0 < z) {ks : ℕ → ℝ} (hk : Tendsto ks atTop (𝓝[≠] 0)) {ν : ProbabilityMeasure ℝ}
    (hν : Tendsto (fun j => X.scaledLaw z (ks j)) atTop (𝓝 ν))
    (hpos : 0 < (ν : Measure ℝ) (Ioi 0)) : 3/2 ≤ z := by
  by_contra! hz'
  let δ := (3/2-z)/2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hz')
  have hδ' : δ < 3/2 := by dsimp [δ]; linarith
  have htail := (tail_decay_tendsto X hδ hδ').comp hk
  have hn (η : ℝ) (hη : 0 < η) : (ν : Measure ℝ) (Ioi η) = 0 := by
    have hg : Tendsto (fun j => (Dk (ks j))^δ) atTop (𝓝 0) := by
      simpa [Function.comp_def,Real.zero_rpow hδ.ne'] using ((Real.continuous_rpow_const hδ.le).tendsto 0).comp (Dk_tendsto_zero.comp hk)
    have hm : ∀ᶠ j in atTop, (X.scaledLaw z (ks j) : Measure ℝ) (Ioi η) ≤
        (X.S (ks j)) {ω : ℝ | (Dk (ks j))^(3/2-δ) ≤ |ω|} := by
      filter_upwards [hk.eventually eventually_Dk_pos,hg.eventually (gt_mem_nhds hη)] with j hD hsmall
      change (X.S (ks j)).map (fun ω : ℝ => |ω|/(Dk (ks j))^z) (Ioi η) ≤ _
      rw [Measure.map_apply (by fun_prop) measurableSet_Ioi]
      apply measure_mono
      intro ω hw
      change η < |ω|/(Dk (ks j))^z at hw
      rw [lt_div_iff₀ (Real.rpow_pos_of_pos hD _)] at hw
      change (Dk (ks j))^δ < η at hsmall
      change (Dk (ks j))^(3/2-δ) ≤ |ω|
      rw [show 3/2-δ=δ+z by dsimp [δ]; ring, Real.rpow_add hD]
      exact ((mul_lt_mul_of_pos_right hsmall (Real.rpow_pos_of_pos hD _)).trans hw).le
    have hEn : Tendsto (fun j => (X.S (ks j)) {ω : ℝ | (Dk (ks j))^(3/2-δ) ≤ |ω|}) atTop (𝓝 0) := by
      haveI := fun j => X.S_prob (ks j)
      exact (ENNReal.tendsto_toReal_zero_iff (fun _ => measure_ne_top _ _)).mp htail
    have hEn' := tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0:ℝ≥0∞)))
      hEn (Eventually.of_forall fun j => (bot_le : 0 ≤ (X.scaledLaw z (ks j) : Measure ℝ) (Ioi η))) hm
    have hport := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hν (isOpen_Ioi (a := η))
    rw [hEn'.liminf_eq] at hport
    exact le_antisymm hport bot_le
  have cov : (Ioi (0:ℝ)) ⊆ ⋃ n : ℕ, Ioi (1/((n:ℝ)+1)) := by
    intro x hx
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (mem_Ioi.mp hx)
    exact mem_iUnion.mpr ⟨n,hn⟩
  have hnull := measure_mono_null cov (measure_iUnion_null (fun n : ℕ => hn (1/((n:ℝ)+1)) (by positivity)))
  exact hpos.ne' hnull

/-- **cor:freq-tail(iv)**: if the laws of `|ω|/D_k^z` under `S_k` converge weakly along `k_j → 0` to a
law with mass on `(0,∞)` and have a bounded moment of some positive order, then `z = 3/2`; for every
regular chain. -/
theorem freq_scaling_rigidity (c : LConsts) (M : ℕ → ℝ) (X : LChain c H) (hR : X.Regular M)
    {z : ℝ} (hz : 0 < z) {ks : ℕ → ℝ} (hk : Tendsto ks atTop (𝓝[≠] 0)) {ν : ProbabilityMeasure ℝ}
    (hν : Tendsto (fun j => X.scaledLaw z (ks j)) atTop (𝓝 ν))
    (hpos : 0 < (ν : Measure ℝ) (Ioi 0)) (hbounded : ∃ p M' : ℝ, 0 < p ∧ ∀ j : ℕ,
      (∫ y : ℝ, |y|^p ∂(X.scaledLaw z (ks j) : Measure ℝ)) ≤ M') :
    z = 3/2 := by
  apply le_antisymm _ (weak_positive_forces_ge X hz hk hν hpos)
  by_contra! hz'
  obtain ⟨p,M',hp,h⟩ := hbounded
  obtain ⟨j,hj⟩ := (((scaled_moment_diverges c M X hR hp hz').comp hk).eventually_gt_atTop M').exists
  exact (not_lt_of_ge (h j)) hj

end Kpz.LaxChain
namespace Kpz.Main
open Kpz.Setting Kpz.Transport
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
theorem frequency_scaling_rigidity (hd : 2 ≤ d) (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0)
    {z : ℝ} (hz : 0 < z) {ks : ℕ → ℝ} (hk : Tendsto ks atTop (𝓝[≠] 0)) {ν : ProbabilityMeasure ℝ}
    (hν : Tendsto (fun j => scaledFrequencyLaw hqH hq0 hq z (ks j)) atTop (𝓝 ν))
    (hpos : 0 < (ν : Measure ℝ) (Ioi 0)) (hbounded : ∃ p M : ℝ, 0 < p ∧ ∀ j : ℕ,
      (∫ y : ℝ, |y|^p ∂(scaledFrequencyLaw hqH hq0 hq z (ks j) : Measure ℝ)) ≤ M) :
    z = 3/2 := by
  obtain ⟨c,-,hX⟩ := swap_regular hd
  obtain ⟨X,hR,-,hS,-⟩ := hX q hqH hq0 hq
  have e : ∀ w k, scaledFrequencyLaw hqH hq0 hq w k = X.scaledLaw w k := fun w k => by
    apply Subtype.ext
    show (Sk q k).map _ = (X.S k).map _
    rw [hS]
  simp_rw [e] at hν hbounded
  exact LaxChain.freq_scaling_rigidity _ _ X hR hz hk hν hpos hbounded
end Kpz.Main
