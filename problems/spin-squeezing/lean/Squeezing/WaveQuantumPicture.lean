module

public import Squeezing.WaveQuantumTransport

@[expose] public section

/-!
# The interaction-picture derivative
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset


open NormedSpace
variable {T : Type*} [NormedRing T] [NormedAlgebra ℂ T]

local instance : NormedAlgebra ℝ T := NormedAlgebra.restrictScalars ℝ ℂ T
variable {ι : Type*} {u : ℝ} {A : T} {a : ℝ → ι → T}

theorem word_derivative (xs : List ι) (h : ∀ i, HasDerivAt (fun t => a t i) (bracket (a u i) A) u) :
    HasDerivAt (word a xs) (bracket (word a xs u) A) u := by
  induction xs with
  | nil =>
    change HasDerivAt (fun _ => (1:T)) (bracket 1 A) u
    rw [bracket,one_mul,mul_one,sub_self]
    exact hasDerivAt_const u (1 : T)
  | cons i xs ih =>
    have hh := (h i).mul ih
    have hs : word a (i::xs) = fun t => a t i*word a xs t := by
      funext t
      simp [word]
    rw [hs]
    convert hh using 1
    simp only [bracket,mul_sub,sub_mul,mul_assoc]
    abel

variable [CompleteSpace T]

def evolve (G : T) (u : ℝ) := exp (u • G)

theorem backward (G : T) (u : ℝ) :
    HasDerivAt (fun t => evolve G (-t)) (-(G*evolve G (-u))) u := by
  have hh := (hasDerivAt_exp_smul_const' G (-u)).scomp u (hasDerivAt_id' u).neg
  rw [neg_one_smul] at hh
  exact hh

theorem interaction_derivative (A V : T) (W : ℝ → T)
    (h : HasDerivAt W (bracket (W u) A) u) :
    HasDerivAt (fun t => evolve (A+V) t * W t * evolve (A+V) (-t))
      (evolve (A+V) u * bracket V (W u) * evolve (A+V) (-u)) u := by
  have hh := ((hasDerivAt_exp_smul_const (A+V) u).mul h).mul (backward (A+V) u)
  convert hh using 1
  · rfl
  simp only [evolve,bracket,Pi.mul_apply,mul_add,add_mul,mul_sub,sub_mul,mul_neg,mul_assoc]
  abel

theorem field_derivative (A W : T) (u : ℝ) :
    HasDerivAt (fun t => evolve A (-t)*W*evolve A t)
      (bracket (evolve A (-u)*W*evolve A u) A) u := by
  have hh := ((backward A u).mul_const W).mul (hasDerivAt_exp_smul_const A u)
  convert hh using 1
  · rfl
  simp only [evolve,bracket,neg_mul,mul_assoc]
  abel

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]


def frame (G : T) (f : T →L[ℂ] H) (t : ℝ) : T →ₗ[ℂ] H :=
  f.toLinearMap.comp ((LinearMap.mulRight ℂ (evolve G (-t))).comp
    (LinearMap.mulLeft ℂ (evolve G t)))

omit [CompleteSpace T] in
theorem frame_apply (G : T) (f : T →L[ℂ] H) (t : ℝ) (W : T) :
    frame G f t W = f (evolve G t*W*evolve G (-t)) := rfl

/-- For bounded generators the derivative assumption of the word
estimate follows from the free equation of each individual field. -/
theorem frame_derivative (A V : T) (f : T →L[ℂ] H) (xs : List ι)
    (h : ∀ i, HasDerivAt (fun t => a t i) (bracket (a u i) A) u) :
    HasDerivAt (fun t => frame (A+V) f t (word a xs t))
      (frame (A+V) f u (bracket V (word a xs u))) u :=
  (f.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt u
    (interaction_derivative A V _ (word_derivative xs h))

end Squeezing.WaveQuantum
