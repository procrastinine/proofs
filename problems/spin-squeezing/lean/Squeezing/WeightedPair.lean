module

public import Squeezing.WeightedSpectrum

@[expose] public section

/-!
# The two signed tests associated with a single scale
-/

noncomputable section
namespace Squeezing.WeightedTorque
open ChainOperators Conjecture GuardHilbert HybridGibbs Mixed MixedNoise
open GraphEnergy GraphEnergy.Thermal GraphEnergy.MeanField ProductEnergy
open Velocity Velocity.Pointer TowerIdentity
open Ward hiding ad
open scoped InnerProductSpace
variable {N : ℕ} {σ L R A B G T D : Op N} {x s t b z C K : ℝ}


namespace Spectrum
variable (a : Spectrum T)
def E (s : ℝ) := a.eval (even s)
def O (s : ℝ) := a.eval (odd s)
def H (s : ℝ) := a.eval (high s)
def plus (s : ℝ) := a.H s + a.O s
def minus (s : ℝ) := a.H s - a.O s

theorem complement (s : ℝ) : a.H s = 1 - a.E s := by
  have h := a.sub (fun _ => 1) (even s)
  rw [a.one] at h
  exact h

theorem times_even (hs : 0 < s) : T*a.E s = (s:ℂ) • a.O s := by
  have h := congrArg a.eval (show (fun x => id x * even s x) = (fun x => s*odd s x)
    from funext fun _ => (scaled_even hs _).1)
  rw [a.mul,a.ident,a.scale] at h
  exact h

theorem times_odd (hs : 0 < s) : T*a.O s = (s:ℂ) • a.H s := by
  have h := congrArg a.eval (show (fun x => id x * odd s x) = (fun x => s*high s x)
    from funext fun _ => (scaled_even hs _).2)
  rw [a.mul,a.ident,a.scale] at h
  exact h

theorem plus_symm (s : ℝ) : (a.plus s).toLinearMap.IsSymmetric :=
  (a.symm (high s)).add (a.symm (odd s))

theorem minus_symm (s : ℝ) : (a.minus s).toLinearMap.IsSymmetric :=
  (a.symm (high s)).sub (a.symm (odd s))

theorem norm_pair (hs : 0 < s) : ‖a.plus s‖ ≤ 2 ∧ ‖a.minus s‖ ≤ 2 := by
  have hh : ‖a.H s‖ ≤ 1 := a.norm_le zero_le_one (fun x => by
    rw [abs_of_nonneg (high_unit hs x).1];exact (high_unit hs x).2)
  have ho : ‖a.O s‖ ≤ 1 := a.norm_le zero_le_one (odd_unit hs)
  exact ⟨(norm_add_le _ _).trans (by linarith only [hh,ho]),
    (norm_sub_le _ _).trans (by linarith only [hh,ho])⟩

theorem circle (hs : 0 < s) : a.plus s ^ 2 + a.minus s ^ 2 = a.H s + a.H s := by
  have h := congrArg a.eval (show (fun x => (high s x + odd s x)^2 +
      (high s x - odd s x)^2) = (fun x => high s x + high s x)
    from funext fun x => (circles hs x).trans (two_mul _))
  rw [a.add,a.square,a.square,a.add,a.sub,a.add] at h
  exact h

theorem mass_eval (s : ℝ) : a.eval (mass s) = (s:ℂ) • (a.H s+a.H s) := by
  have h : mass s = fun x => s*(high s x + high s x) :=
    funext fun x => by unfold mass;ring
  rw [h,a.scale,a.add]
  rfl

theorem response_eval (s : ℝ) : a.eval (response s) =
    (s:ℂ) • (a.plus s*T*a.plus s - a.minus s*T*a.minus s) := by
  let p := fun x => high s x + odd s x
  let q := fun x => high s x - odd s x
  have h : response s = fun x => s*(p x*id x*p x - q x*id x*q x) := by
    funext x
    simp only [response,p,q,id_eq]
    ring
  rw [h,a.scale,a.sub,a.mul,a.mul,a.mul,a.mul,a.ident]
  unfold p q
  rw [a.add,a.sub]
  rfl

end Spectrum

end Squeezing.WeightedTorque
