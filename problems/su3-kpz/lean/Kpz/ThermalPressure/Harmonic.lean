import Kpz.ThermalPressure.Global

/-!
# The adjoint fundamental solution of the fusion equation
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


def hor (U : Family d) : Family d := fun i z => ∑ j ∈ H i, U j z
def ver (U : Family d) : Family d := fun i z => ∑ j ∈ V i, U j z
def rim (U : Family d) : Family d := fun i z => U i (z+tip) + U i (z-tip)
def defect (U : Family d) : Family d := fun i z =>
  rim U i z - ((1-(base i:ℂ))*hor U i z + (base i:ℂ)*ver U i z)

def harmonic (i : RowIndex d) (z : ℂ) :=
  (amplitude i.1:ℂ)/d * view (seed d) i.1 i.2 z

lemma hor_eq (U : Family d) (a : Jet.Plane d) (n : ℕ) (z : ℂ) :
    hor U (a,n) z = (if n = 0 then 0 else U (a,n-1) z) + U (a,n+1) z := by
  by_cases hn : n=0
  · simp [hor,H,hn]
  have ht : (a,n+1) ≠ (a,n-1) := by simp;omega
  simp [hor,H,hn,ht,add_comm]

lemma ver_eq (U : Family d) (a : Jet.Plane d) (n : ℕ) (z : ℂ) :
    ver U (a,n) z = ∑ b ∈ adjacent a, U (b,n) z := by
  rw [ver,V,Finset.sum_image]
  · rfl
  · exact fun _ _ _ _ h => (Prod.mk.inj h).1

lemma seed_identity (a : Jet.Plane d) (n : ℕ) (z : ℂ) :
    let g := view (seed d)
    let r := g a n (z+tip)+g a n (z-tip)
    r + (size d n:ℂ)⁻¹*((amplitude a:ℂ)*r -
      ∑ b ∈ adjacent a, (amplitude b:ℂ)*g b n z) =
      (if n=0 then 0 else g a (n-1) z) + g a (n+1) z := by
  have he := congrArg (read z) (congrFun (congrFun (equation_seed d) n) a)
  have hz : read z (point d 1 1 n a) = 0 := by rw [point]; split <;> simp [read_origin]
  have ht : prior d n (seed d) a = if n=0 then 0 else seed d (n-1) a := by
    cases n <;> simp [prior_zero,prior_succ]
  rw [hz,equation_apply,Pi.sub_apply,Pi.sub_apply,ht] at he
  simp only [step, LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply,Pi.smul_apply,
    across_apply,lateral_apply,map_sub,map_add,map_smul,map_sum,read_Z,smul_eq_mul,
    apply_ite (read z),map_zero] at he
  rw [show ∀ x y z : ℂ, x-y-z=x-(y+z) by intros;abel,sub_eq_zero] at he
  exact he

lemma balance {a : Jet.Plane d} {n : ℕ} {r q h : ℂ}
    (he : r+(size d n:ℂ)⁻¹*((amplitude a:ℂ)*r-q)=h) :
    (amplitude a:ℂ)/d * r =
      (1-(base (a,n):ℂ))*((amplitude a:ℂ)/d*h)+(base (a,n):ℂ)*(q/d) := by
  rw [←he]
  linear_combination (q/d-(amplitude a:ℂ)/d*r) * (base_odds a n)

theorem harmonic_exact (i : RowIndex d) (z : ℂ) : defect harmonic i z = 0 := by
  rcases i with ⟨a,n⟩
  rw [defect,ver_eq,hor_eq,rim,sub_eq_zero]
  have he := balance (seed_identity a n z)
  simp only [harmonic]
  rw [←mul_add,he,Finset.sum_div]
  simp only [mul_add,mul_ite,mul_zero,div_mul_eq_mul_div]

end Kpz.ThermalPressure
