module

public import Quench.Three.Characters.ThetaSeries

/-!
# Four combinations of theta quotients with distinct translation phases
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Modular

open Complex hiding eta
open scoped Real
open FourPhase ModularForm

variable {z : ℂ}

/-- These combinations are indexed in order of the translation phases. -/
def combine {R : Type*} [AddGroup R] (i : Index) (g : ℕ → R) : R :=
  ![g 1 - g 11 + g 19 - g 29, g 7 - g 17 + g 13 - g 23, g 3 - g 27, g 9 - g 21] i

def f (i : Index) (z : ℂ) := combine i fun k => strand k z

theorem f_diff (i : Index) (z : ℂ) (hz : 0 < z.im) : DifferentiableAt ℂ (f i) z := by
  have h (m : ℕ) := strand_diff m z hz
  fin_cases i
  · exact (((h 1).sub (h 11)).add (h 19)).sub (h 29)
  · exact (((h 7).sub (h 17)).add (h 13)).sub (h 23)
  · exact (h 3).sub (h 27)
  exact (h 9).sub (h 21)

theorem strand_translate (m : ℕ) (i : Index) (z : ℂ) (n : ℤ)
    (h : power m 0 - 1/24 = rho i + n) :
    strand m (z+1) = phases.z i * strand m z := by
  rw [strand_T,h,turn_add,turn_int,mul_one,phases_eq,turn,mul_one,mul_comm _ (rho i:ℂ)]

theorem f_T (i : Index) (z : ℂ) (_hz : 0 < z.im) : f i (z+1) = phases.z i * f i z := by
  have h := fun m i n => strand_translate m i z n
  fin_cases i
  · simp [f,combine,h 1 0 0 (by norm_num [power,rho,number]),
      h 11 0 1 (by norm_num [power,rho,number]),h 19 0 3 (by norm_num [power,rho,number]),
      h 29 0 7 (by norm_num [power,rho,number]),mul_sub,mul_add]
  · simp [f,combine,h 7 1 0 (by norm_num [power,rho,number]),
      h 17 1 2 (by norm_num [power,rho,number]),h 13 1 1 (by norm_num [power,rho,number]),
      h 23 1 4 (by norm_num [power,rho,number]),mul_sub,mul_add]
  · simp [f,combine,h 3 2 0 (by norm_num [power,rho,number]),
      h 27 2 6 (by norm_num [power,rho,number]),mul_sub]
  · simp [f,combine,h 9 3 0 (by norm_num [power,rho,number]),
      h 21 3 3 (by norm_num [power,rho,number]),mul_sub]

def single (m k : ℕ) : ℤ :=
  (if k=m then 1 else 0) + (if k=60-m then 1 else 0)

def cosineWeight (i : Index) (k : ℕ) : ℤ := combine i fun m => single m k

theorem single_recovery (m : ℕ) (hm : 0 < m) (hm' : m < 60) (z : ℂ) :
    ∑ k : Fin 60, (single m k.val:ℂ) * strand k.val z = 2 * strand m z := by
  have h : 60-m < 60 := by omega
  have hd (j : ℕ) (hj : j < 60) :
      ∑ k : Fin 60, (if k.val=j then (1:ℂ) else 0) * strand k.val z = strand j z := by
    simp_rw [show ∀ k : Fin 60, k.val=j ↔ k=⟨j,hj⟩ from fun k => ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩]
    simp
  simp only [single,Int.cast_add,apply_ite Int.cast,Int.cast_one,Int.cast_zero,
    add_mul,sum_add_distrib,hd m hm',hd _ h,strand_reflect hm'.le,two_mul]

theorem recover (i : Index) (z : ℂ) :
    ∑ k : Fin 60, (cosineWeight i k.val:ℂ) * strand k.val z = 2 * f i z := by
  fin_cases i <;> norm_num [f,cosineWeight,combine,Int.cast_add,Int.cast_sub,add_mul,sub_mul,
    sum_add_distrib,sum_sub_distrib,single_recovery,mul_add,mul_sub]

theorem combine_transform (i : Index) (g : ℕ → Fin 60 → ℂ) (v : Fin 60 → ℂ) (b : ℂ) :
    (combine i fun m => (∑ k, g m k * v k) / b) =
      (∑ k, (combine i fun m => g m k) * v k) / b := by
  fin_cases i <;> simp [combine,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,sub_div,add_div]

end Quench.Potts.Three.Modular
end
