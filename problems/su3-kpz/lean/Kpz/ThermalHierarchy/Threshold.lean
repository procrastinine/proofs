module

public import Kpz.ThermalHierarchy.Secant
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# A sharp thermal threshold from the velocity of a different flow

For a fixed higher flow c let h be the coefficient of nearest-neighbour
exchange. The static derivative in the direction h e + c measures the
velocity of the flow one step earlier in the hierarchy. The supremum
of the negative velocity over all states decides whether a positive
inverse temperature can give a cancellation. We prove this using just
a tangent inequality and a midpoint, without differentiating the
location of a root.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace Kpz.ThermalHierarchy

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Directional derivative along a finite flow d from state x. -/
def direction (M : E → ℝ) (x d : E) := deriv (fun t : ℝ => M (x + t • d)) 0

theorem direction_shift (M : E → ℝ) (x d : E) (s : ℝ) :
    direction M (x + s • d) d = deriv (fun t : ℝ => M (x + t • d)) s := by
  have he : (fun t : ℝ => M (x + s • d + t • d)) = fun t => M (x + (s + t) • d) := by
    ext t
    rw [add_smul,add_assoc]
  rw [direction,he]
  simpa only [add_zero] using
    deriv_comp_const_add (fun t : ℝ => M (x + t • d)) s 0

theorem direction_ray (M : E → ℝ) (d : E) (s : ℝ) :
    direction M (s • d) d = deriv (fun t : ℝ => M (t • d)) s := by
  simpa using direction_shift M 0 d s

namespace CutPotential

variable {M : E → ℝ} {d : E} (p : CutPotential M)
include p

theorem direction_increases (hd : d ≠ 0) (x : E) :
    direction M x d < direction M (x+d) d := by
  have h := (p.line_strict hd x).strictMonoOn_deriv (fun t _ => p.line_diff x d t)
    (mem_univ 0) (mem_univ 1) zero_lt_one
  rw [← direction_shift,← direction_shift] at h
  simpa using h

/-- A single state with positive directional derivative forces positivity
far out on the ray through the product trace. -/
theorem positive_ray {x : E} (h : 0 < direction M x d) :
    ∃ t : ℝ, 0 < t ∧ 0 < M (t • d) := by
  let b := |M ((2:ℝ) • x)| + |M x| + 1
  have hb : 0 < b := by unfold b; positivity
  let t := b / direction M x d
  have ht := div_pos hb h
  have he : direction M x d * t = b := mul_div_cancel₀ _ h.ne'
  have h₁ : M x + direction M x d * t ≤ M (x + t • d) := by
    simpa [direction] using tangent (p.line x d) (p.line_diff x d 0) t
  have h₂ := p.convex.2 (mem_univ ((2:ℝ) • x)) (mem_univ ((2*t) • d))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rw [show (1/2:ℝ) • (2:ℝ) • x + (1/2:ℝ) • (2*t) • d = x + t • d by module,
    smul_eq_mul,smul_eq_mul] at h₂
  refine ⟨2*t,by positivity,?_⟩
  unfold b at he
  linarith [le_abs_self (M ((2:ℝ) • x)),neg_le_abs (M x),abs_nonneg (M ((2:ℝ) • x))]

theorem positive_direction (hd : d ≠ 0) {t : ℝ} (ht : 0 < t) (h : 0 ≤ M (t • d)) :
    0 < direction M (t • d) d := by
  have hx := (p.ray_strict hd).slope_lt_deriv (mem_univ _) (mem_univ _) ht (p.ray_diff d t)
  rw [slope_def_field,zero_smul,p.zero,sub_zero,sub_zero] at hx
  rw [direction_ray]
  exact lt_of_le_of_lt (div_nonneg h ht.le) hx

theorem positive_root_iff {C : ℝ} (hC : 0 < C) (hd : d ≠ 0)
    (h₀ : 0 < overlap M C d 0) :
    (∃ β : ℝ, 0 < β ∧ overlap M C d β = 0) ↔ ∃ x, 0 < direction M x d := by
  constructor
  · rintro ⟨β,hβ,hz⟩
    rw [p.overlap_eq C d hβ.ne',div_eq_zero_iff] at hz
    have he := (mul_eq_zero.mp (hz.resolve_right hβ.ne')).resolve_left (neg_ne_zero.mpr hC.ne')
    exact ⟨β • d,p.positive_direction hd hβ he.ge⟩
  · rintro ⟨x,hx⟩
    obtain ⟨t,ht,hy⟩ := p.positive_ray hx
    have hs : overlap M C d t < 0 := by
      rw [p.overlap_eq C d ht.ne']
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hC) hy) ht
    have hc := (p.overlap_analytic C d).continuousOn.mono (subset_univ (Icc 0 t))
    obtain ⟨β,_,hβ⟩ := intermediate_value_Icc' ht.le hc (show (0:ℝ) ∈
        Icc (overlap M C d t) (overlap M C d 0) from ⟨hs.le,h₀.le⟩)
    exact ⟨β, (p.cancellation hC hd hβ).2.2.1.mpr h₀,hβ⟩

end CutPotential

/-- The pair (e,c) describes exchange and a nonzero combination of higher
flows. The signed current susceptibility u is for the preceding flow.
Its ratio to χ is the first-moment velocity. -/
structure VelocityTest (M : E → ℝ) (e c : E) (C : ℝ) (χ u : E → ℝ) : Prop where
  cut : CutPotential M
  casimir : 0 < C
  genuine : ∀ h : ℝ, h • e + c ≠ 0
  positive : ∀ x, 0 < χ x
  trace : u 0 = 0
  drift : ∀ x (h : ℝ), direction M x (h • e + c) = -2/C * (h * χ x + u x)
  speed : BddAbove (range fun x => -u x / χ x)

/-- The supremum in up:eq:16 runs over every finite state, including
directions transverse to both of the selected flows. -/
def threshold (χ u : E → ℝ) := sSup (range fun x => -u x / χ x)

namespace VelocityTest

variable {M : E → ℝ} {e c : E} {C : ℝ} {χ u : E → ℝ} (p : VelocityTest M e c C χ u)
include p

theorem velocity_iff (x : E) (h : ℝ) :
    0 < direction M x (h • e + c) ↔ h < -u x / χ x := by
  rw [p.drift,lt_div_iff₀ (p.positive x)]
  have hn : -2 / C < 0 := div_neg_of_neg_of_pos (by norm_num) p.casimir
  rw [← smul_eq_mul, smul_pos_iff_of_neg_left hn]
  constructor <;> intro hx <;> linarith

theorem trace_overlap (h : ℝ) : overlap M C (h • e + c) 0 = 2 * χ 0 * h := by
  rw [overlap_zero, ← direction_ray,zero_smul,p.drift,p.trace]
  have := p.casimir
  field_simp
  ring

theorem velocity_lt (x : E) : -u x / χ x < threshold χ u := by
  let a := -u x / χ x
  have hz : direction M x (a • e + c) = 0 := by
    rw [p.drift]
    unfold a
    rw [div_mul_cancel₀ _ (p.positive x).ne',neg_add_cancel,mul_zero]
  have hx := p.cut.direction_increases (p.genuine a) x
  rw [hz,p.velocity_iff] at hx
  exact lt_csSup_of_lt p.speed (mem_range_self (x + (a • e + c))) hx

theorem threshold_pos : 0 < threshold χ u := by
  simpa [p.trace] using p.velocity_lt 0

theorem exists_iff {h : ℝ} (hh : 0 < h) :
    (∃ β : ℝ, 0 < β ∧ overlap M C (h • e + c) β = 0) ↔ h < threshold χ u := by
  have h₀ : 0 < overlap M C (h • e + c) 0 := by
    rw [p.trace_overlap]; exact mul_pos (mul_pos (by norm_num) (p.positive 0)) hh
  rw [p.cut.positive_root_iff p.casimir (p.genuine h) h₀,threshold,
    lt_csSup_iff p.speed (range_nonempty _)]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨_,mem_range_self x,(p.velocity_iff x h).mp hx⟩
  · rintro ⟨_,⟨x,rfl⟩,hx⟩
    exact ⟨x,(p.velocity_iff x h).mpr hx⟩

end VelocityTest

end Kpz.ThermalHierarchy
