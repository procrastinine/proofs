import Kpz.Transport.MomentsRigidity
import Mathlib.Topology.Instances.EReal.Lemmas

noncomputable section
open Filter Set Real MeasureTheory Matrix
open scoped Topology
namespace Kpz.Main

open Kpz.Setting
open Kpz.Transport
variable {d : ℕ} [NeZero d]

theorem frequency_first_window_liminf (hd : 2 ≤ d) {q : Matrix (Fin d) (Fin d) ℂ}
    (hH : qᴴ=q) (h0 : q ≠ 0) (hq : trace q=0) {δ : ℝ} (hδ : 0 < δ) :
    (bd d : EReal) ≤ liminf (fun k => (((∫ ω in {ω : ℝ | 0 < |ω| ∧ |ω| < (Dk k)^(3/2-δ)}, |ω| ∂Sk q k) /
      freqScale k : ℝ) : EReal)) (𝓝[≠] (0:ℝ)) := by
  apply (le_liminf_iff).2
  intro y hy
  induction y using EReal.rec with
  | bot => exact Eventually.of_forall fun _ => EReal.bot_lt_coe _
  | coe y =>
    have hy' := EReal.coe_lt_coe_iff.mp hy
    filter_upwards [frequency_first_liminf hd hδ ((bd d-y)/2) (by linarith)] with k hk
    exact EReal.coe_lt_coe_iff.mpr (lt_of_lt_of_le (by linarith) (hk q hH h0 hq))
  | top => exact (not_lt_of_ge le_top hy).elim

/-- The first-moment and probability windows use the same dimension-only constant. -/
theorem frequency_sharp_window (hd : 2 ≤ d) : ∃ A : ℝ, 0 ≤ A ∧
    (∀ᶠ k in 𝓝[≠] (0:ℝ), ∀ q : Matrix (Fin d) (Fin d) ℂ, qᴴ=q → q ≠ 0 → trace q=0 →
      (bd d/2)*freqScale k ≤ ∫ ω in {ω : ℝ | 0 < |ω| ∧ |ω| < window A k}, |ω| ∂Sk q k) ∧
    ∀ a : ℝ, 0 < a → a < bd d → ∀ᶠ k in 𝓝[≠] (0:ℝ), ∀ q : Matrix (Fin d) (Fin d) ℂ,
      qᴴ=q → q ≠ 0 → trace q=0 → (bd d-a)/2*exp (-A*Phi (waveLog k)) ≤
      ((Sk q k) {ω : ℝ | a*freqScale k < |ω| ∧ |ω| < window A k}).toReal := by
  obtain ⟨A,hA,T⟩ := frequency_window_first hd
  have hb : 0 < bd d := by unfold bd; positivity
  refine ⟨A,hA,?_,fun a ha hab => ?_⟩
  · simpa only [show bd d-bd d/2=bd d/2 by ring] using T (bd d/2) (half_pos hb)
  · filter_upwards [T ((bd d-a)/2) (by linarith),eventually_Dk_pos] with k hh hk
    intro q hH h0 hq
    haveI := (swapBond d).Sk_prob hH h0 hq k
    have hl := hh q hH h0 hq
    rw [punctured_first_eq, show bd d-(bd d-a)/2=(bd d+a)/2 by ring] at hl
    have h := window_band (integrable_abs_of_ward (Ik_univ hH h0 hq k) (Sk_ward hH h0 hq k))
      (Real.rpow_pos_of_pos hk (3/2)) ha.le (exp_pos _) hl
    simpa only [freqScale,window,neg_mul,exp_neg,div_eq_mul_inv] using h

end Kpz.Main

namespace Kpz.LaxChain

open Kpz.Transport

/-- **thm:freq-moments(v)** for every regular chain: the three moment regimes with common loss
constants. Below order one the lower bound has a loss; at and below order 4/3 the upper bound has a
loss. -/
theorem freq_moment_regimes (c : LConsts) (M : ℕ → ℝ) : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
    ∀ p : ℝ, 0 < p → ∃ l u : ℝ, 0 < l ∧ l ≤ u ∧ ∀ᶠ k in 𝓝[≠] (0:ℝ),
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (X : LChain c H), X.Regular M →
      l*(Dk k)^(min (3*p/2) 2)*(if p<1 then exp (-A*Phi (waveLog k)) else 1) ≤ freqMoment (X.S k) p ∧
      freqMoment (X.S k) p ≤ u*(Dk k)^(min (3*p/2) 2)*(if p≤4/3 then exp (B*Phi (waveLog k)) else 1) := by
  obtain ⟨A,hA,L⟩ := freq_moment_lower c
  obtain ⟨B,hB,V⟩ := freq_upper_critical c
  refine ⟨A,B,hA,hB,fun p hp => ?_⟩
  rcases le_or_gt p (4/3) with h | h
  · simp only [min_eq_left (by linarith : 3*p/2 ≤ 2),if_pos h]
    obtain ⟨u,hu,V'⟩ := V p hp h
    have lower : ∃ l : ℝ, 0 < l ∧ ∀ᶠ k in 𝓝[≠] (0:ℝ), ∀ (H : Type) [NormedAddCommGroup H]
        [InnerProductSpace ℂ H] [CompleteSpace H] (X : LChain c H),
        l*(Dk k)^(3*p/2)*(if p<1 then exp (-A*Phi (waveLog k)) else 1) ≤ freqMoment (X.S k) p := by
      by_cases h1 : p<1
      · simpa only [if_pos h1] using L p hp (by linarith)
      · simpa only [if_neg h1,mul_one] using freq_moment_lower_jensen c (le_of_not_gt h1) (by linarith : p ≤ 2)
    obtain ⟨l,hl,L'⟩ := lower
    refine ⟨l,max l u,hl,le_max_left _ _,?_⟩
    filter_upwards [V',L',eventually_Dk_pos] with k v w hk
    intro H _ _ _ X _
    refine ⟨w H X,(v H X).trans ?_⟩
    gcongr
    exact le_max_right _ _
  · simp only [min_eq_right (by linarith : 2 ≤ 3*p/2),if_neg (by linarith : ¬p<1),if_neg h.not_ge]
    obtain ⟨l,u,hl,hlu,H⟩ := freq_moment_supercritical c M h
    refine ⟨l,u,hl,hlu,Eventually.of_forall fun k H' _ _ _ X hR => ?_⟩
    simpa only [mul_one,Real.rpow_two] using H H' X hR k

end Kpz.LaxChain

namespace Kpz.Main

open Kpz.Setting
open Kpz.Transport
variable {d : ℕ} [NeZero d]

/-- All three moment regimes, with uniformity in the charge matrix and common loss constants.
Below order one the lower bound has a loss. At and below order 4/3 the upper bound has a loss. -/
theorem frequency_moment_regimes (hd : 2 ≤ d) : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
    ∀ p : ℝ, 0 < p → ∃ l u : ℝ, 0 < l ∧ l ≤ u ∧ ∀ᶠ k in 𝓝[≠] (0:ℝ),
      ∀ q : Matrix (Fin d) (Fin d) ℂ, qᴴ=q → q ≠ 0 → trace q=0 →
      l*(Dk k)^(min (3*p/2) 2)*(if p<1 then exp (-A*Phi (waveLog k)) else 1) ≤ freqMoment (Sk q k) p ∧
      freqMoment (Sk q k) p ≤ u*(Dk k)^(min (3*p/2) 2)*(if p≤4/3 then exp (B*Phi (waveLog k)) else 1) := by
  obtain ⟨c,-,hX⟩ := swap_regular hd
  obtain ⟨A,B,hA,hB,T⟩ := LaxChain.freq_moment_regimes (LaxChain.toL c) _
  refine ⟨A,B,hA,hB,fun p hp => ?_⟩
  obtain ⟨l,u,hl,hlu,h⟩ := T p hp
  refine ⟨l,u,hl,hlu,?_⟩
  filter_upwards [h] with k h
  intro q hH h0 hq
  obtain ⟨X,hR,-,hS,-⟩ := hX q hH h0 hq
  exact hS ▸ h (Fibre.Kf d) X hR

/-- Parts (iv) and (v) with the same dimension-only window parameter in the cutoff, the band
probability lower bound and the subunit moment lower bound. -/
structure FrequencyWindowAndBounds (d : ℕ) [NeZero d] (A B : ℝ) : Prop where
  first : ∀ᶠ k in 𝓝[≠] (0:ℝ), ∀ q : Matrix (Fin d) (Fin d) ℂ, qᴴ=q → q ≠ 0 → trace q=0 →
    (bd d/2)*freqScale k ≤ ∫ ω in {ω : ℝ | 0 < |ω| ∧ |ω| < window A k}, |ω| ∂Sk q k
  band : ∀ a : ℝ, 0 < a → a < bd d → ∀ᶠ k in 𝓝[≠] (0:ℝ), ∀ q : Matrix (Fin d) (Fin d) ℂ,
    qᴴ=q → q ≠ 0 → trace q=0 → (bd d-a)/2*exp (-A*Phi (waveLog k)) ≤
    ((Sk q k) {ω : ℝ | a*freqScale k < |ω| ∧ |ω| < window A k}).toReal
  moments : ∀ p : ℝ, 0 < p → ∃ l u : ℝ, 0 < l ∧ l ≤ u ∧ ∀ᶠ k in 𝓝[≠] (0:ℝ),
    ∀ q : Matrix (Fin d) (Fin d) ℂ, qᴴ=q → q ≠ 0 → trace q=0 →
    l*(Dk k)^(min (3*p/2) 2)*(if p<1 then exp (-A*Phi (waveLog k)) else 1) ≤ freqMoment (Sk q k) p ∧
    freqMoment (Sk q k) p ≤ u*(Dk k)^(min (3*p/2) 2)*(if p≤4/3 then exp (B*Phi (waveLog k)) else 1)

theorem frequency_window_and_moment_regimes (hd : 2 ≤ d) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ FrequencyWindowAndBounds d A B := by
  obtain ⟨S,hS,F,G⟩ := frequency_sharp_window hd
  obtain ⟨V,B,hV,hB,H⟩ := frequency_moment_regimes hd
  let A := max S V
  have hSA : S ≤ A := le_max_left _ _
  have hVA : V ≤ A := le_max_right _ _
  have hw (k : ℝ) (hk : 0 < Dk k) : window S k ≤ window A k := by
    unfold window
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hk.le _)
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right hSA (Phi_nonneg _))
  have hLoss {v : ℝ} (hv : v ≤ A) (k : ℝ) : exp (-A*Phi (waveLog k)) ≤ exp (-v*Phi (waveLog k)) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hv) (Phi_nonneg _))
  refine ⟨A,B,hS.trans hSA,hB,⟨?_,?_,?_⟩⟩
  · filter_upwards [F,eventually_Dk_pos] with k f hk
    intro q hH h0 hq
    haveI := (swapBond d).Sk_prob hH h0 hq k
    have hi := integrable_abs_of_ward (Ik_univ hH h0 hq k) (Sk_ward hH h0 hq k)
    exact (f q hH h0 hq).trans (setIntegral_mono_set hi.integrableOn (ae_of_all _ fun x => abs_nonneg x)
      (ae_of_all _ fun _ h => ⟨h.1,h.2.trans_le (hw k hk)⟩))
  · intro a ha hab
    filter_upwards [G a ha hab,eventually_Dk_pos] with k g hk
    intro q hH h0 hq
    haveI := (swapBond d).Sk_prob hH h0 hq k
    exact (mul_le_mul_of_nonneg_left (hLoss hSA k) (by linarith)).trans ((g q hH h0 hq).trans
      (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (fun x h => ⟨h.1,h.2.trans_le (hw k hk)⟩))))
  · intro p hp
    obtain ⟨l,u,hl,hlu,h⟩ := H p hp
    refine ⟨l,u,hl,hlu,?_⟩
    filter_upwards [h,eventually_Dk_pos] with k g hk
    intro q hH h0 hq
    obtain ⟨h₁,h₂⟩ := g q hH h0 hq
    refine ⟨le_trans ?_ h₁,h₂⟩
    by_cases hp' : p<1
    · simp only [if_pos hp']
      exact mul_le_mul_of_nonneg_left (hLoss hVA k) (mul_nonneg hl.le (Real.rpow_nonneg hk.le _))
    · simp only [if_neg hp',le_refl]
end Kpz.Main

