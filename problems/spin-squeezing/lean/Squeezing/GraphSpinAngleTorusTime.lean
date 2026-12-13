module

public import Squeezing.GraphSpinAngleFamilyTime
public import Squeezing.GraphSpinAngleTorusPower

@[expose] public section

/-!
# The time interval for squeezing and the sharp law away from its minimum
-/

noncomputable section
namespace Squeezing.GraphSpin.Angle
open ChainOperators GraphDynamics GraphCost GuardHilbert OAT CubicTime Filter
  Conjecture MixedNoise PairNoise
open scoped Topology


open GraphEnergy.Torus (Point Magnet interaction extra extra_top label power)
open Sparse (angular nuSharp nuSmall threshold)
variable {d : ℕ} {n L : ℕ → ℕ} [∀ k, NeZero (L k)] {p J Jz C β b : ℝ}
    {K : ∀ k, Op (n k+2)} {t : ℕ → ℝ}

private theorem threshold_lt {q r : ℝ} (h : q < r) (hr : r ≤ 1/2) :
    threshold q < threshold r := by
  have hh := Real.sqrt_lt_sqrt (by linarith : 0 ≤ 3-2*r)
    (by linarith : 3-2*r < 3-2*q)
  rw [Sparse.threshold,Sparse.threshold]
  linarith only [hh]

theorem outer_critical (hd : 0 < d) (hβ : 0 < β) (hu : β < 1/2) (h : β ≠ 1/3) :
    nuSharp*d < threshold (outerExponent β)*d := by
  rw [←Sparse.threshold_sharp]
  refine mul_lt_mul_of_pos_right (threshold_lt ?_ (outer_range hβ hu).2.le)
    (by exact_mod_cast hd)
  rw [outerExponent,lt_max_iff]
  rcases lt_or_gt_of_ne h with h|h
  · left; linarith
  right; linarith

namespace Torus
variable (h : Magnet d p J Jz K) (e : ∀ k, Fin (n k+2) ≃ Point d (L k))
include h

/-- Within a bounded multiple of the square-root time we get
vanishing squeezing precisely when 1 ≪ t ≪ √N. -/
theorem scalable_iff (hp : p < nuSmall*d)
    (ht : ∀ᶠ k in atTop, t k ∈ times (n k) C) :
    (∃ q : ℕ → ℝ, Tendsto q atTop (𝓝 0) ∧ ∀ᶠ k in atTop,
      squeezeWitness (Protection.schrodinger (interaction e p J Jz K k) (t k) (plusX (n k+2))) (q k)) ↔
      Tendsto t atTop atTop ∧
      Tendsto (fun k => t k/Real.sqrt (particles (n k))) atTop (𝓝 0) := by
  obtain ⟨_,_,hs⟩ := protocol h e hp
  exact hs.witness_iff ht

theorem outer_law (hp : p < nuSmall*d) (ht : Tendsto t atTop atTop)
    (he : Tendsto (fun k => t k/Real.sqrt (particles (n k))) atTop (𝓝 0))
    (ho : Outer n t (angular e p J Jz)) :
    Tendsto (fun k => Mixed.cost (quench (interaction e p J Jz K k) (t k)) /
      target (n k) ((J-Jz)*t k/2) 0) atTop (𝓝 1) := by
  obtain ⟨_,hc,hs⟩ := protocol h e hp
  exact hs.outer_law hc (Eventually.of_forall fun k => (Sparse.angular_pos e p J Jz k).le) ht he ho


/-- At t ∼ b N^β the sharp law is controlled by the larger of
N^(1/2−β) and N^(2β−1/2), which agree exactly at β = 1/3. -/
theorem power_law (hβ : 0 < β) (hu : β < 1/2) (hb : 0 < b)
    (ht : Tendsto (fun k => t k/particles (n k)^β) atTop (𝓝 b))
    (hp : p < threshold (outerExponent β)*d) :
    Tendsto (fun k => Mixed.cost (quench (interaction e p J Jz K k) (t k)) /
      target (n k) ((J-Jz)*t k/2) 0) atTop (𝓝 1) := by
  have hq := outer_range hβ hu
  have hs : p < nuSmall*d := by
    rw [←Sparse.threshold_small]
    exact hp.trans (mul_lt_mul_of_pos_right (threshold_lt hq.2 le_rfl)
      (by exact_mod_cast h.dim))
  have he := Sparse.angular_limit e h.size h.dim h.exponent h.range h.axial h.easy.le hq.1
    ((Sparse.exponent_lt_iff h.dim h.range hq.2.le).mpr hp)
  have hh := power_times h.size hβ hu hb ht
  exact outer_law h e hs hh.1 hh.2 (Outer.power h.size hβ hu hb ht
    (Eventually.of_forall fun k => (Sparse.angular_pos e p J Jz k).le) he)

end Torus

namespace Power
variable (hd : 0 < d) (hp : 0 ≤ p)
include hp

theorem scalable_iff (h : p < nuSmall*d) (hz : 0 ≤ Jz) (hJ : Jz < J)
    (ht : ∀ᶠ k in atTop, t k ∈ times (extra d k) C) :
    (∃ q : ℕ → ℝ, Tendsto q atTop (𝓝 0) ∧ ∀ᶠ k in atTop,
      squeezeWitness (Protection.schrodinger (power hd p J Jz k) (t k)
        (plusX (extra d k+2))) (q k)) ↔
      Tendsto t atTop atTop ∧
      Tendsto (fun k => t k/Real.sqrt (particles (extra d k))) atTop (𝓝 0) := by
  have h' := h
  rw [←Sparse.threshold_small] at h'
  exact Torus.scalable_iff (Magnet.zero (extra_top hd) hd hp
    (Sparse.threshold_range hd le_rfl h'.le) hz hJ) (label hd) h ht

theorem power_law (hz : 0 ≤ Jz) (hJ : Jz < J) (hβ : 0 < β) (hu : β < 1/2) (hb : 0 < b)
    (ht : Tendsto (fun k => t k/particles (extra d k)^β) atTop (𝓝 b))
    (h : p < threshold (outerExponent β)*d) :
    Tendsto (fun k => Mixed.cost (quench (power hd p J Jz k) (t k)) /
      target (extra d k) ((J-Jz)*t k/2) 0) atTop (𝓝 1) :=
  Torus.power_law (Magnet.zero (extra_top hd) hd hp
    (Sparse.threshold_range hd (outer_range hβ hu).2.le h.le) hz hJ) (label hd) hβ hu hb ht h

theorem critical_law (h : p ≤ nuSharp*d) (hz : 0 ≤ Jz) (hJ : Jz < J)
    (hβ : 0 < β) (hu : β < 1/2) (hw : β ≠ 1/3) (hb : 0 < b)
    (ht : Tendsto (fun k => t k/particles (extra d k)^β) atTop (𝓝 b)) :
    Tendsto (fun k => Mixed.cost (quench (power hd p J Jz k) (t k)) /
      target (extra d k) ((J-Jz)*t k/2) 0) atTop (𝓝 1) :=
  power_law hd hp hz hJ hβ hu hb ht (h.trans_lt (outer_critical hd hβ hu hw))

end Power

end Squeezing.GraphSpin.Angle
