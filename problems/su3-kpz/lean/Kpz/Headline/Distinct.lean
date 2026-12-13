module

public import Kpz.Headline.Wave
public import Kpz.Profile.WaveUniformShape

/-!
# A fixed band that distinguishes two profiles

At time N³ the Fourier variable used here is k/N². The scale of
the trial curve is free to depend on N. The same interval of k
works at all sufficiently late times and in the scaling limit.
-/

@[expose] public section

noncomputable section

open Real Set Filter Matrix
open scoped Topology

namespace Kpz.Headline

open Kpz.Profile.UniformColour

/-- Every proposed width has a witness in the indicated band. -/
def BandGap (F w : ℝ → ℝ) (ε : ℝ := 1/10^7) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ k ∈ Icc (1/10^12:ℝ) (10^5),
    ε < |F k - cosine w (a*k)|

theorem BandGap.transfer {F R w : ℝ → ℝ} (h : BandGap F w (101/10^9))
    (he : ∀ k, |k| ≤ 10^5 → |R k - F k| < 1/10^9) : BandGap R w := by
  intro a ha
  obtain ⟨k,hk,hs⟩ := h a ha
  have hk₀ := le_trans (by norm_num : 0 ≤ (1/10^12:ℝ)) hk.1
  have hb := he k (by rw [abs_of_nonneg hk₀]; exact hk.2)
  refine ⟨k,hk,?_⟩
  rw [abs_sub_comm] at hb
  linarith only [abs_sub_le (F k) (R k) (cosine w (a*k)), hs, hb]

/-- Starting with the normalized traces of the open permutation chain,
the limiting transform and all sufficiently late rescaled transforms
are separated from every dilation of w. -/
def Distinct {d : ℕ} (q : Matrix (Fin d) (Fin d) ℂ) (w : ℝ → ℝ) : Prop :=
  ∃ (c : ℝ → ℤ → ℝ) (F : ℝ → ℝ), Thermodynamic q c ∧
    (∀ k, Tendsto (fun N => rescaled c N k) atTop (𝓝 (F k))) ∧
    BandGap F w ∧ ∀ᶠ N : ℝ in atTop, BandGap (rescaled c N) w

variable {d : ℕ} {q : Matrix (Fin d) (Fin d) ℂ} {w F : ℝ → ℝ} {c : ℝ → ℤ → ℝ}

/-- The thermodynamic trace exists and every realization of it has a
late-time discrepancy on the same bounded frequency interval. No positive
width can give convergence even at almost every frequency. -/
def Excludes (q : Matrix (Fin d) (Fin d) ℂ) (w : ℝ → ℝ) : Prop :=
  (∃ c, Thermodynamic q c) ∧ ∀ c, Thermodynamic q c →
    (∀ᶠ N : ℝ in atTop, BandGap (rescaled c N) w (101/10^9)) ∧
    ∀ a : ℝ, 0 < a → ¬ ∀ᵐ k : ℝ,
      Tendsto (fun N => rescaled c N k) atTop (𝓝 (cosine w (a*k)))

theorem symmetric_band {F : ℝ → ℝ} {a ε : ℝ} (he : Function.Even F)
    (hb : ∀ k ∈ Icc (1/10^12:ℝ) (10^5), |F k - cosine w (a*k)| ≤ ε) :
    ∀ k, |k| ∈ Icc (1/10^12:ℝ) (10^5) → |F k - cosine w (a*k)| ≤ ε := by
  intro k hk
  have h := hb _ hk
  rcases le_total 0 k with hp|hp
  · rwa [abs_of_nonneg hp] at h
  rwa [abs_of_nonpos hp, he k, mul_neg, cosine_even w] at h

lemma rescaled_even (c : ℝ → ℤ → ℝ) (N : ℝ) : Function.Even (rescaled c N) := by
  intro k
  simp only [rescaled, neg_div, neg_mul, cos_neg]

/-- In particular the limiting shape cannot equal any scaled copy,
regardless of the choice of a thermodynamic limit or a notation for it. -/
theorem Distinct.no_fit (h : Distinct q w) (hc : Thermodynamic q c)
    (hF : ∀ k, Tendsto (fun N => rescaled c N k) atTop (𝓝 (F k)))
    (a : ℝ) (ha : 0 < a) : ¬ ∀ k, F k = cosine w (a*k) := by
  obtain ⟨c',G,hc',hG,hgap,_⟩ := h
  have heq := hc'.unique hc
  subst c'
  obtain ⟨k,_,hk⟩ := hgap a ha
  intro hfit
  rw [tendsto_nhds_unique (hG k) (hF k), hfit k, sub_self, abs_zero] at hk
  norm_num at hk

theorem distinct_of_margin (hc : Thermodynamic q c)
    (hF : ∀ k, Tendsto (fun N => rescaled c N k) atTop (𝓝 (F k)))
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℝ in atTop, ∀ k, |k| ≤ 10^5 →
      |rescaled c N k - F k| < ε)
    (hg : BandGap F w (101/10^9)) : Distinct q w := by
  refine ⟨c,F,hc,hF,hg.transfer (by intros; simp),?_⟩
  filter_upwards [hu (1/10^9) (by norm_num)] with N hN
  exact hg.transfer hN

end Kpz.Headline
