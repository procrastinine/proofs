module

public import Quench.Potts.Columns.BlockMesh
public import Quench.Kubo.ComplexHeat

/-!
# First variation of the mesh with two independent block operators
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Spatial.Slab

open Matrix Heat
open scoped Classical

universe u
variable {C Y : Type u} [Fintype C] [DecidableEq C] [Fintype Y] [DecidableEq Y]
  {β d : ℝ} {n l p : ℕ} {a : C → ℝ}

local notation "Ω" n:arg => (Fin n → C)
local notation "Op" n:arg => (Matrix (Fin n → C) (Fin n → C) ℂ)


open Kubo
open scoped Matrix.Norms.Operator

def core (β : ℝ) (a : C → ℝ) (n : ℕ) :=
  β • G (C := C) (finRotate n) + Matrix.diagonal (fun x : Ω n => ∑ i, a (x i))

def plain (β : ℝ) (a : C → ℝ) (n : ℕ) (d : ℝ) :=
  close β d (step β a d (0 : Op n))

def joint (β : ℝ) (a : C → ℝ) (D : Op n) (E : Op l) (d : ℝ) :=
  close β d (join (step β a d D) (step β a d E))

theorem plain_eq (b c : Ω n) : plain β a n d b c =
    ((Real.exp (d * ∑ i, a (c i)) * rectangle (finRotate n) (d*β) b c : ℝ) : ℂ) := by
  simp only [plain,close,step,of_apply,Matrix.zero_apply,mul_zero,add_zero,bonds,along,across,
    rectangle,prod_mul_distrib,← Real.exp_sum,← mul_sum,mul_assoc,Complex.ofReal_mul]

theorem plain_zero (β : ℝ) (a : C → ℝ) (n : ℕ) : plain β a n 0 = 1 := by
  ext b c
  by_cases h : b = c <;> simp [plain_eq, rectangle_zero, Matrix.one_apply,h]

theorem plain_deriv (β : ℝ) (a : C → ℝ) (b c : Ω n) :
    HasDerivAt (fun d => plain β a n d b c) (embed (Ω n) (core β a n) b c) 0 := by
  have h : HasDerivAt (fun d : ℝ => rectangle (finRotate n) (d*β) b c)
      (G (finRotate n) b c * β) 0 := by
    have ht := (hasDerivAt_id' (0:ℝ)).mul_const β
    simpa only [Function.comp_def,one_mul] using
      HasDerivAt.comp 0 (by rw [zero_mul];exact rectangle_deriv (finRotate n) b c :
        HasDerivAt (fun d => rectangle (finRotate n) d b c) _ ((0:ℝ)*β)) ht
  have he := ((hasDerivAt_id' (0:ℝ)).mul_const (∑ i, a (c i))).exp
  simp only [plain_eq]
  refine (he.fun_mul h).ofReal_comp.congr_deriv ?_
  rw [core,embed_apply,Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply]
  by_cases hb : b = c <;> simp [hb,rectangle_zero] <;> ring

omit [Fintype C] in
theorem join_zero (b c : Ω n) :
    step β a 0 (0 : Op n) b c = (1 : Op n) b c := by
  simp only [step,of_apply,across,zero_mul,add_zero,Real.exp_zero,one_mul,
    prod_delta, Matrix.zero_apply,mul_zero,Matrix.one_apply]
  by_cases h : b = c <;> simp [h,δ]

theorem joint_parts (D : Op n) (E : Op l) (b c : Ω (n+l)) :
    joint β a D E d b c = plain β a (n+l) d b c +
      (d:ℂ) * ((join D (step β a d E) b c + join (step β a d (0 : Op n)) E b c) *
        bonds β d c) := by
  simp only [joint,plain,close,step,join,of_apply,Matrix.zero_apply,mul_zero,add_zero,
    Fin.prod_univ_add,Complex.ofReal_mul]
  ring

theorem joint_zero (β : ℝ) (a : C → ℝ) (D : Op n) (E : Op l) :
    joint β a D E 0 = 1 := by
  ext b c
  simp [joint_parts,plain_zero]

theorem joint_deriv (β : ℝ) (a : C → ℝ) (D : Op n) (E : Op l) (b c : Ω (n+l)) :
    HasDerivAt (fun d => joint β a D E d b c)
      ((embed (Ω (n+l)) (core β a (n+l)) + join D (1 : Op l) + join (1 : Op n) E) b c) 0 := by
  let h := fun d : ℝ => (join D (step β a d E) b c +
    join (step β a d (0 : Op n)) E b c) * bonds β d c
  have hh : DifferentiableAt ℝ h 0 := by
    simp only [h,join,of_apply,step,across,bonds,along]
    fun_prop
  have h₀ : h 0 = join D (1 : Op l) b c + join (1 : Op n) E b c := by
    have hs {k : ℕ} (M : Op k) : step β a 0 M = 1 := by
      ext x y
      rw [← join_zero (β := β) (a := a)]
      simp [step]
    simp [h,hs,bonds,along]
  simp only [joint_parts]
  refine ((plain_deriv β a b c).fun_add
    ((hasDerivAt_id' (0:ℝ)).ofReal_comp.fun_mul hh.hasDerivAt)).congr_deriv ?_
  simp only [Matrix.add_apply,h₀,Complex.ofReal_zero,zero_mul,Complex.ofReal_one,
    one_mul,add_zero,add_assoc]

end Quench.Potts.Spatial.Slab
end
