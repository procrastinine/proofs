module

public import Squeezing.MixedNoiseAsymptotics

@[expose] public section

/-!
# A threshold from a dynamical bound on the cross moment

Suppose $|B|\le C+|A|$ at all observed times and $d=cA^2/N$.
Vanishing cost requires $c\to0$ at any such times. Conversely, along
a family of good unrotated readouts with $q\to0$, bounded $q A^2$
and a macroscopic mean spin, $c\to0$ suffices.
-/

noncomputable section
namespace Squeezing.MixedNoise

open ChainOperators Mixed Filter
open scoped NNReal Topology

namespace Centered

variable {N : ℕ} {ρ : Op N} {q c C A : ℝ} {d : ℝ≥0}

theorem tilt_lower (h : Centered ρ) (hB : |cross ρ| ≤ C+|A|)
    (hc : 0 ≤ c) (hd : c*A^2/N ≤ (d:ℝ)) (hw : Witness (common d ρ) q) :
    c ≤ q*(1+(2+C^2)*c) := by
  rcases hc.eq_or_lt with he|hc
  · rw [←he,mul_zero,add_zero,mul_one]
    exact (h.rotate d).witness_nonnegative hw
  have hl := general_floor h.size h.positive h.trace h.y h.z h.axial hB hc hd hw
  rw [div_le_iff₀ (by positivity)] at hl
  apply le_trans (show c = 1*c by ring).le
  apply le_trans (mul_le_mul_of_nonneg_right hl hc.le)
  exact le_of_eq (by field_simp; ring)

theorem tilt_upper (h : Centered ρ) (hw : Witness ρ q) (hq : q ≤ 1/2)
    (hc : 0 ≤ c) (hd : (d:ℝ) ≤ c*A^2/N) :
    relativeVariance ρ d ≤ 2*c*(q*A^2) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast h.size
  have hp := (h.plane.mp hw).1
  have hf : 1/(1+cross ρ^2) ≤ trialCost ρ := by
    rw [trialCost,div_le_div_iff₀ (by positivity) (by positivity)]
    linear_combination (1+cross ρ^2)*h.det_lower
  rw [le_div_iff₀ hn,mul_comm (d:ℝ)] at hd
  calc
    relativeVariance ρ d ≤ c*A^2/(1+cross ρ^2) :=
      div_le_div_of_nonneg_right hd (by positivity)
    _ = c*A^2*(1/(1+cross ρ^2)) := by ring
    _ ≤ c*A^2*(2*q) := mul_le_mul_of_nonneg_left (hf.trans (h.near_trial hw hq))
      (by positivity)
    _ = _ := by ring

end Centered

variable {N : ℕ → ℕ} {ρ : (n : ℕ) → Op (N n)} {d : ℕ → ℝ≥0}
  {A c q : ℕ → ℝ} {C L ε : ℝ}

theorem tilt_necessary (h : ∀ᶠ n in atTop, Centered (ρ n))
    (hB : ∀ᶠ n in atTop, |cross (ρ n)| ≤ C+|A n|) (hc : ∀ᶠ n in atTop, 0 ≤ c n)
    (hd : ∀ᶠ n in atTop, c n*A n^2/(N n:ℝ) ≤ (d n:ℝ))
    (hw : Vanishing (fun n => common (d n) (ρ n))) :
    Tendsto c atTop (𝓝 0) := by
  obtain ⟨q,hq,hw⟩ := hw
  have ht := hq.const_mul 2
  rw [mul_zero] at ht
  have hu := hq.mul_const (2+C^2)
  rw [zero_mul] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht hc
  filter_upwards [h,hB,hc,hd,hw,hu.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2))]
    with n hn hb hc' hd' hw' hsmall
  linear_combination 2*hn.tilt_lower hb hc' hd' hw' + (2*c n)*hsmall

theorem tilt_sufficient (h : ∀ᶠ n in atTop, Centered (ρ n)) (he : 0 < ε)
    (hp : ∀ᶠ n in atTop, ε ≤ magnetization (ρ n)^2)
    (hq : Tendsto q atTop (𝓝 0)) (hw : ∀ᶠ n in atTop, Witness (ρ n) (q n))
    (hl : ∀ᶠ n in atTop, q n*A n^2 ≤ L)
    (hc : ∀ᶠ n in atTop, 0 ≤ c n) (hd : ∀ᶠ n in atTop, (d n:ℝ) ≤ c n*A n^2/(N n:ℝ))
    (hc' : Tendsto c atTop (𝓝 0)) :
    Vanishing (fun n => common (d n) (ρ n)) := by
  rw [macroscopic_iff h he hp]
  refine ⟨⟨q,hq,hw⟩,?_⟩
  have ht := (hc'.const_mul 2).mul_const L
  rw [mul_zero,zero_mul] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards with n
    positivity
  filter_upwards [h,hw,hl,hc,hd,hq.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2))]
    with n hn hw' hl' hc' hd' hsmall
  exact (hn.tilt_upper hw' hsmall hc' hd').trans
    (mul_le_mul_of_nonneg_left hl' (by positivity))

theorem tilt_iff (h : ∀ᶠ n in atTop, Centered (ρ n)) (he : 0 < ε)
    (hp : ∀ᶠ n in atTop, ε ≤ magnetization (ρ n)^2)
    (hq : Tendsto q atTop (𝓝 0)) (hw : ∀ᶠ n in atTop, Witness (ρ n) (q n))
    (hl : ∀ᶠ n in atTop, q n*A n^2 ≤ L)
    (hB : ∀ᶠ n in atTop, |cross (ρ n)| ≤ C+|A n|) (hc : ∀ᶠ n in atTop, 0 ≤ c n)
    (hd : ∀ᶠ n in atTop, (d n:ℝ) = c n*A n^2/(N n:ℝ)) :
    Vanishing (fun n => common (d n) (ρ n)) ↔ Tendsto c atTop (𝓝 0) :=
  ⟨tilt_necessary h hB hc (hd.mono fun _ hn => hn.ge),
   tilt_sufficient h he hp hq hw hl hc (hd.mono fun _ hn => hn.le)⟩

end Squeezing.MixedNoise
