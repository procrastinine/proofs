module

public import Kpz.ThermalHierarchy.Threshold
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The exceptional inverse temperature

Below the speed threshold a positive exchange coefficient has exactly
one cancellation. Its inverse temperature tends to infinity at the
threshold. The proof also isolates the special cases of a vanishing
exchange coefficient, pure exchange and a negative coefficient.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace Kpz.ThermalHierarchy

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {M : E → ℝ} {C : ℝ}

theorem direction_smul_of_diff (x d : E) (a : ℝ)
    (h : Differentiable ℝ (fun t : ℝ => M (x + t • d))) :
    direction M x (a • d) = a * direction M x d := by
  have ht := ((h (0 * a)).hasDerivAt.comp (0:ℝ)
    ((hasDerivAt_id' (0:ℝ)).mul_const a)).deriv
  simpa only [direction,Function.comp_def,zero_mul,one_mul,mul_smul,mul_comm a] using ht

namespace CutPotential

variable (p : CutPotential M)
include p

theorem direction_smul (x d : E) (a : ℝ) :
    direction M x (a • d) = a * direction M x d :=
  direction_smul_of_diff x d a (p.line_diff x d)

/-- Line differentiability and the midpoint inequality already imply
linearity of the first variation. -/
theorem direction_add (x d e : E) :
    direction M x (d + e) = direction M x d + direction M x e := by
  let f (u : E) (t : ℝ) := M (x + t • u)
  let g (t : ℝ) := (1/2:ℝ)*f ((2:ℝ) • d) t + (1/2:ℝ)*f ((2:ℝ) • e) t - f (d+e) t
  have hmin : IsLocalMin g 0 := by
    refine Eventually.of_forall (fun t => ?_)
    change g 0 ≤ g t
    have ht := p.convex.2 (mem_univ (x + t • (2:ℝ) • d)) (mem_univ (x + t • (2:ℝ) • e))
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    rw [show (1/2:ℝ) • (x + t • (2:ℝ) • d) + (1/2:ℝ) • (x + t • (2:ℝ) • e) =
      x + t • (d + e) by module,smul_eq_mul,smul_eq_mul] at ht
    simp only [g,f,zero_smul,add_zero]
    linarith
  have hf (u : E) : HasDerivAt (f u) (direction M x u) 0 := (p.line_diff x u 0).hasDerivAt
  have h := (((hf ((2:ℝ) • d)).const_mul (1/2)).add
    ((hf ((2:ℝ) • e)).const_mul (1/2))).sub (hf (d+e))
  have he := h.deriv.symm.trans hmin.deriv_eq_zero
  rw [p.direction_smul,p.direction_smul] at he
  linarith

theorem no_cancellation {d : E} (hC : 0 < C) (hd : ∀ x, direction M x d < 0) (t : ℝ) :
    0 < overlap M C d t := by
  have hder (s : ℝ) : deriv (fun b : ℝ => M (b • d)) s < 0 := by
    rw [← direction_ray]; exact hd _
  have hm := strictAnti_of_deriv_neg hder
  rcases lt_trichotomy t 0 with ht|rfl|ht
  · have hx := hm ht
    simp only [zero_smul,p.zero] at hx
    rw [p.overlap_eq C d ht.ne]
    exact div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hC) hx) ht
  · rw [overlap_zero]
    exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr hC) (hder 0)
  · have hx := hm ht
    simp only [zero_smul,p.zero] at hx
    rw [p.overlap_eq C d ht.ne']
    exact div_pos (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hC) hx) ht

theorem reversal (C : ℝ) (d : E) (t : ℝ) :
    overlap M C (-d) (-t) = -overlap M C d t := by
  by_cases ht : t = 0
  · rw [ht,neg_zero,overlap_zero,overlap_zero,← direction_ray,← direction_ray,
      zero_smul,zero_smul,← neg_one_smul ℝ d,p.direction_smul]
    ring
  rw [p.overlap_eq C _ (neg_ne_zero.mpr ht),p.overlap_eq C _ ht,neg_smul,smul_neg,neg_neg]
  ring

end CutPotential

namespace VelocityTest

variable {e c : E} {χ u : E → ℝ} (p : VelocityTest M e c C χ u)
include p

theorem exchange (x : E) : direction M x e = -2/C * χ x := by
  have h₀ := p.drift x 0
  have h₁ := p.drift x 1
  rw [zero_smul,zero_add,zero_mul,zero_add] at h₀
  rw [one_smul,p.cut.direction_add,h₀,one_mul] at h₁
  linarith

theorem pure (β : ℝ) : 0 < overlap M C e β :=
  p.cut.no_cancellation p.casimir (fun x => by
    rw [p.exchange]
    exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by norm_num) p.casimir) (p.positive x)) β

theorem flat (β : ℝ) : overlap M C c β = 0 ↔ β = 0 := by
  have hx := p.trace_overlap 0
  have hc := p.genuine 0
  simp only [zero_smul,zero_add,mul_zero] at hx hc
  exact (p.cut.cancellation p.casimir hc hx).2.1 β

theorem above {h : ℝ} (hh : threshold χ u ≤ h) (β : ℝ) :
    0 < overlap M C (h • e + c) β := by
  apply p.cut.no_cancellation p.casimir
  intro x
  have hx := (p.velocity_lt x).trans_le hh
  rw [div_lt_iff₀ (p.positive x)] at hx
  rw [p.drift]
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by norm_num) p.casimir) (by linarith)

theorem below {h : ℝ} (hh : 0 < h) (hs : h < threshold χ u) :
    ∃ β : ℝ, 0 < β ∧ deriv (overlap M C (h • e + c)) β < 0 ∧
      ∀ t, overlap M C (h • e + c) t = 0 ↔ t = β := by
  obtain ⟨β,hβ,hz⟩ := (p.exists_iff hh).mpr hs
  obtain ⟨hd,he,_⟩ := p.cut.cancellation p.casimir (p.genuine h) hz
  exact ⟨β,hβ,hd,he⟩

/-- The positive inverse temperature diverges as exchange approaches
the threshold. This form is independent of any choice of inverse
function outside the interval where roots exist. -/
theorem diverges (B : ℝ) :
    ∀ᶠ h : ℝ in 𝓝[<] (threshold χ u), ∃ β, B < β ∧ 0 < β ∧
      ∀ t, overlap M C (h • e + c) t = 0 ↔ t = β := by
  let b := |B| + 1
  have hb : 0 < b := by unfold b; positivity
  have hB : B < b := by unfold b; linarith [le_abs_self B]
  have hc : Continuous (fun h : ℝ => overlap M C (h • e + c) b) := by
    have he : (fun h : ℝ => overlap M C (h • e + c) b) =
        fun h => -C * M (b • c + h • b • e) / b := by
      funext h
      rw [p.cut.overlap_eq C _ hb.ne',smul_add,smul_comm b h,add_comm]
    rw [he]
    exact (continuous_const.mul (p.cut.line_diff _ _).continuous).div_const _
  have hpos := (hc.tendsto (threshold χ u)).eventually_const_lt (p.above le_rfl b)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds p.threshold_pos),
    mem_nhdsWithin_of_mem_nhds hpos] with h hs hh hx
  obtain ⟨β,hβ,_,he⟩ := p.below hh hs
  have hbβ : b < β := (p.cut.overlap_strictAnti p.casimir (p.genuine h)).lt_iff_gt.mp
    (((he β).mpr rfl).trans_lt hx)
  exact ⟨β,hB.trans hbβ,hβ,he⟩

end VelocityTest

end Kpz.ThermalHierarchy
