module

public import Quench.Three.Characters.EulerSlope

/-!
# The first descendant in each chiral numerator

Shifting the Gaussian powers once more isolates the constant and
linear terms. Only the zero lattice point of each theta series can
contribute at these orders.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Modular

open Complex FourPhase

local notation "∞ᵢ" => (comap Complex.im (atTop : Filter ℝ))

def Slope (F : ℂ → ℂ) (a b : ℂ) :=
  Tendsto (fun z => (F z-a)/turn 1 z) ∞ᵢ (𝓝 b)

variable {F G : ℂ → ℂ} {a b c d : ℂ} {m : ℕ} {x : ℝ}

theorem Slope.add (h : Slope F a b) (k : Slope G c d) : Slope (fun z => F z+G z) (a+c) (b+d) :=
  (Tendsto.add h k).congr fun z => by ring

theorem Slope.sub (h : Slope F a b) (k : Slope G c d) : Slope (fun z => F z-G z) (a-c) (b-d) :=
  (Tendsto.sub h k).congr fun z => by ring

def shiftedTheta (x : ℝ) (m : ℕ) (z : ℂ) := theta m z / turn x z

theorem theta_constant (hm : m < 30) (hx : x+1 ≤ 8) (he : x = power m 0) :
    Slope (shiftedTheta x m) 1 0 := by
  refine (theta_lead hm hx).congr fun z => ?_
  rw [← he,show x-(x+1) = 0-1 by ring,turn_sub,show turn 0 z = 1 by simp [turn],
    turn_add,shiftedTheta]
  ring

theorem theta_linear (hm : m < 30) (hx : x+1 ≤ 8) (he : x+1 = power m 0) :
    Slope (shiftedTheta x m) 0 1 := by
  have h := theta_lead hm hx
  rw [← he,sub_self] at h
  have ht := h.add_const 1
  rw [zero_add] at ht
  refine ht.congr fun z => ?_
  rw [show turn 0 z = 1 by simp [turn],sub_add_cancel,turn_add,sub_zero,shiftedTheta,div_div]

theorem theta_higher (hm : m < 30) (hx : x+1 ≤ 8) (he : x+1 < power m 0) :
    Slope (shiftedTheta x m) 0 0 := by
  have ht := (theta_lead hm hx).add (turn_zero (sub_pos.mpr he))
  rw [add_zero] at ht
  refine ht.congr fun z => ?_
  rw [sub_add_cancel,turn_add,sub_zero,shiftedTheta,div_div]

def numerator (i : Index) (z : ℂ) :=
  combine i fun m => shiftedTheta (rho i+1/24) m z

theorem numerator_slope (i : Index) :
    Slope (numerator i) 1 (![-1,1,0,0] i) := by
  have hx : rho i + 1/24 + 1 ≤ 8 := by fin_cases i <;> norm_num [rho,number]
  have h₀ := fun m (hm : m < 30) => theta_constant hm hx
  have h₁ := fun m (hm : m < 30) => theta_linear hm hx
  have h₂ := fun m (hm : m < 30) => theta_higher hm hx
  fin_cases i
  · have h := (((h₀ 1 (by decide) (by norm_num [rho,number,power])).sub
      (h₁ 11 (by decide) (by norm_num [rho,number,power]))).add
      (h₂ 19 (by decide) (by norm_num [rho,number,power]))).sub
      (h₂ 29 (by decide) (by norm_num [rho,number,power]))
    norm_num at h
    exact h
  · have h := (((h₀ 7 (by decide) (by norm_num [rho,number,power])).sub
      (h₂ 17 (by decide) (by norm_num [rho,number,power]))).add
      (h₁ 13 (by decide) (by norm_num [rho,number,power]))).sub
      (h₂ 23 (by decide) (by norm_num [rho,number,power]))
    norm_num at h
    exact h
  · have h := (h₀ 3 (by decide) (by norm_num [rho,number,power])).sub
      (h₂ 27 (by decide) (by norm_num [rho,number,power]))
    norm_num at h
    exact h
  have h := (h₀ 9 (by decide) (by norm_num [rho,number,power])).sub
    (h₂ 21 (by decide) (by norm_num [rho,number,power]))
  norm_num at h
  exact h

end Quench.Potts.Three.Modular
end
