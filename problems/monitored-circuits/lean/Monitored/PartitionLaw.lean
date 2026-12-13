module

public import Monitored.StationaryPatch

/-!
# Reduction to the rate at which a two-state boundary partition changes
-/

@[expose] public section
noncomputable section

open Finset Real

namespace Monitored.Clock

open Bonds

variable {I : Type*} [Fintype I] [DecidableEq I] (P : Bonds I)

namespace Update

variable (L : Update I)

def balanced (f : Obs I) : Obs I :=
  fun x => L.act P f x - adjust P univ.toList (L.flux P) f x

theorem balanced_linear (f g : Obs I) (a c : ℝ) :
    L.balanced P (fun x => a * f x + c * g x) =
      fun x => a * L.balanced P f x + c * L.balanced P g x := by
  ext
  simp only [balanced,act_linear,adjust_linear]
  ring

@[simp] theorem balanced_one : L.balanced P (fun _ => 1) = fun _ => 0 := by
  ext
  simp [balanced,adjust_right]

theorem balanced_affine (f : Obs I) (a c : ℝ) :
    L.balanced P (fun x => a * f x + c) = fun x => a * L.balanced P f x := by
  simpa using L.balanced_linear P f (fun _ => 1) a c

theorem balanced_pull {u : Obs I} (hu : Local L.regionᶜ u) (f : Obs I) :
    L.balanced P (fun x => u x * f x) = fun x => u x * L.balanced P f x := by
  unfold balanced
  simp only [act_pull P L hu,adjust_pull P hu (L.flux_local P),mul_sub]

theorem balanced_mean (f : Obs I) : P.avg (L.balanced P f) = 0 := by
  have he := eraseAll_eq P univ.toList (fun i => by simp) (L.flux P)
  unfold balanced
  simp [avg_sub,adjust_left,L.act_avg,he,L.flux_avg]

theorem balanced_square (f : Obs I) :
    P.avg (fun x => f x * L.balanced P f x) = L.energy P f := by
  have he := eraseAll_eq P univ.toList (fun i => by simp) (L.flux P)
  simp only [balanced,mul_sub,avg_sub,adjust_square,he,flux_avg,zero_mul,avg_const,sub_zero]
  linarith only [L.act_square P f]

theorem balanced_external {u : Obs I} (hu : Local L.regionᶜ u) (f : Obs I) :
    P.avg (fun x => u x * L.balanced P f x) = 0 := by
  rw [← L.balanced_pull P hu,balanced_mean]

def mixed (g : Bool → Bool → ℝ) :=
  g true true - g true false - g false true + g false false

def value (q : Sample I → Bool) : Obs I := fun x => flag (q x = true)

/-- When both observations of a region depend on the same Boolean map q, the
generator insertion in the history has exactly one scalar coefficient. -/
theorem projection (q : Sample I → Bool) (g : Bool → Bool → ℝ) :
    P.avg (fun x => L.balanced P (fun y => g (q x) (q y)) x) =
      mixed g * L.energy P (value q) := by
  let a := g false true - g false false
  have he (x : Sample I) : (fun y => g (q x) (q y)) = fun y =>
      (mixed g * value q x + a) * value q y + g (q x) false := by
    funext y
    cases hx : q x <;> cases hy : q y <;> simp [value,hx,hy,mixed,a]
  have hf (x) : L.balanced P (fun y => g (q x) (q y)) x =
      mixed g * (value q x * L.balanced P (value q) x) + a * L.balanced P (value q) x := by
    rw [he,balanced_affine]
    ring
  simp only [hf,avg_add,avg_const_mul,balanced_mean,balanced_square,mul_zero,add_zero]

theorem energy_value (q : Sample I → Bool) :
    L.energy P (value q) = P.avg (fun x => P.avg (fun y =>
      L.rate x y * flag (q x ≠ q (L.put x y)))) / 2 := by
  have h (x y) : (value q x - value q y) ^ 2 = flag (q x ≠ q y) := by
    cases hx : q x <;> cases hy : q y <;> norm_num [value,hx,hy]
  simp only [energy,h]

end Update

variable {E : Type*} [Fintype E] (U : E → Update I)

/-- Stationarity of the sum is the only invariance assumed of the dynamics. -/
def Stationary := ∀ f, P.avg (fun x => ∑ a, (U a).act P f x) = 0

theorem stationary_flux (hp : ∀ i, 0 < P.p i ∧ P.p i < 1) (h : Stationary P U) :
    (fun x => ∑ a, (U a).flux P x) = fun _ => 0 := by
  funext x
  have hw : 0 < P.weight x := prod_pos fun i _ => by
    cases h : x i
    · exact sub_pos.mpr (hp i).2
    · exact (hp i).1
  have hf := h (fun y => flag (y = x))
  simp only [avg_sum,Update.act_avg] at hf
  have hg : P.avg (fun z => (∑ a, (U a).flux P z) * flag (z = x)) = 0 := by
    simpa only [sum_mul,avg_sum] using hf
  unfold avg at hg
  rw [sum_eq_single x] at hg
  · simpa [flag] using (mul_eq_zero.mp hg).resolve_left hw.ne'
  · intro y _ hy
    simp [hy]
  · simp

theorem total_unchanged (hp : ∀ i, 0 < P.p i ∧ P.p i < 1) (h : Stationary P U)
    (f : Obs I) (x : Sample I) :
    ∑ a, (U a).balanced P f x = ∑ a, (U a).act P f x := by
  simp only [Update.balanced,sum_sub_distrib]
  have hz := adjust_sum P univ.toList (fun a => (U a).flux P) f
  rw [stationary_flux P U hp h,adjust_zero] at hz
  rw [← congrFun hz x,sub_zero]

theorem stationary_insertion (hp : ∀ i, 0 < P.p i ∧ P.p i < 1) (h : Stationary P U)
    (H : Sample I → Sample I → ℝ) :
    P.avg (fun x => ∑ a, (U a).act P (H x) x) =
      ∑ a, P.avg (fun x => (U a).balanced P (H x) x) := by
  simp_rw [← total_unchanged P U hp h,avg_sum]

end Monitored.Clock
