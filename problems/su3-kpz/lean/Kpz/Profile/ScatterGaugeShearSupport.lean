import Kpz.Profile.ScatterGaugeTransportDensity
import Kpz.Profile.ScatterRapidityTail

/-!
# Truncation of the moving law

Discard rapidities with |εv| > 1/32 before moving the labels. Their
first-order effect has an integrable fourth-power majorant. On the
remaining marks the width stays comparable to the cutoff throughout
the motion.
-/
noncomputable section
open Set Filter Topology Real MeasureTheory
open scoped ContDiff
namespace Kpz.Profile.Gauge
open Scatter Scatter.Cell

variable {d : ℕ} [NeZero d] {C : Cutoff} {ε r s v : ℝ}

namespace Shear

variable {h : ℝ} {p : Place}

def core : Set Place := {p | p.1 ∈ Icc 1 2}
def zone : Set Place := {p | p.1 ∈ Icc (1/4) 4}
def retained (ε : ℝ) : Set Place := {p | |ε*p.2| ≤ 1/32}

def source (C : Cutoff) (d : ℕ) (ε : ℝ) (p : Place) :=
  (retained ε).indicator (fun q => shape C d q.1 q.2) p

def transported (C : Cutoff) (d : ℕ) (ε s : ℝ) (p : Place) :=
  source C d ε (move (-s*ε) p) / den (-s*ε) p^2

def residual (C : Cutoff) (d : ℕ) (ε s : ℝ) (p : Place) :=
  (transported C d ε s p - shape C d p.1 p.2) / ε

lemma core_zone (hp : p ∈ core) : p ∈ zone :=
  ⟨by linarith [show 1 ≤ p.1 from hp.1],by linarith [show p.1 ≤ 2 from hp.2]⟩

lemma core_upper (hp : p ∈ core) : p ∈ upper := lt_of_lt_of_le zero_lt_one hp.1

lemma support (h : shape C d p.1 p.2 ≠ 0) : p ∈ core := by
  by_contra hc
  apply h
  exact continuumWeight_zero C d 1 zero_lt_one (by simpa only [mul_one] using (show p.1 ∉ Icc 1 2 from hc)) _

lemma scale_bound (he : 0 < ε) (hs : |s| ≤ 1) (hp : p ∈ core)
    (hε : ε ≤ h) (hh : h ≤ 1/32) (hv : |ε*p.2| ≤ h) :
    den (s*ε) p ∈ Icc (1/2:ℝ) 2 := by
  have hw : |s*ε*p.2| ≤ 1/32 := by
    rw [mul_assoc,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans (hv.trans hh)
  have hr : |s*ε*p.1/2| ≤ 1/32 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),abs_mul,abs_mul,
      abs_of_pos he,abs_of_pos (show 0 < p.1 from core_upper hp)]
    exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      (mul_le_mul ((mul_le_of_le_one_left he.le hs).trans (hε.trans hh)) hp.2
        (zero_le_one.trans hp.1) (by norm_num))
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hw 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hr 2
  rw [sq_abs] at h₁ h₂
  rw [Set.mem_Icc,den]
  constructor <;> nlinarith only [h₁,h₂,sq_nonneg (s*ε*p.1/2),sq_nonneg (s*ε*p.2),
    (abs_le.mp hw).1,(abs_le.mp hw).2]

lemma moved_bound (he : 0 < ε) (hs : |s| ≤ 1) (hp : p ∈ core)
    (hε : ε ≤ h) (hh : h ≤ 1/32) (hv : |ε*p.2| ≤ h) :
    move (s*ε) p ∈ zone ∧ |ε*(move (s*ε) p).2| ≤ 4*h := by
  obtain ⟨hl,hu⟩ := scale_bound he hs hp hε hh hv
  have h₀ := he.trans_le hε
  have hd := den_pos (s*ε) (core_upper hp)
  have hr := mul_le_mul hε hp.2 (zero_le_one.trans hp.1) h₀.le
  have hz : ε^2*square p ≤ 2*h^2 := by
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) hv 2
    have h₂ := pow_le_pow_left₀ (mul_nonneg he.le (zero_le_one.trans hp.1)) hr 2
    rw [sq_abs] at h₁
    unfold square
    linarith only [h₁,h₂]
  constructor
  · change p.1 / den (s*ε) p ∈ Icc (1/4:ℝ) 4
    exact ⟨(le_div_iff₀ hd).mpr (by linarith [hp.1]),(div_le_iff₀ hd).mpr
      (by linarith [hp.2])⟩
  change |ε*((p.2+s*ε*square p)/den (s*ε) p)| ≤ _
  rw [←mul_div_assoc,abs_div,abs_of_pos hd,div_le_iff₀ hd,mul_add]
  refine (abs_add_le _ _).trans ((add_le_add hv (show |ε*(s*ε*square p)| ≤ 2*h^2 from ?_)).trans ?_)
  · rw [show ε*(s*ε*square p) = s*(ε^2*square p) by ring,abs_mul,
      abs_of_nonneg (show 0 ≤ ε^2*square p by unfold square;positivity)]
    exact (mul_le_of_le_one_left (by unfold square;positivity) hs).trans hz
  · nlinarith only [mul_le_mul_of_nonneg_left hl h₀.le,
      mul_le_mul_of_nonneg_left hh h₀.le,h₀]

end Shear
end Kpz.Profile.Gauge
