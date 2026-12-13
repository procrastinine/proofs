module

public import Quench.Three.Fusion.Tangent
public import Quench.Three.Contour.Constant

/-!
# The path of four transfer fields on the three-state ring

At complex argument t the two translates are t − 1/2 and t + 1/2.
Their signs follow the convention for the rotated variable in the
contour identity. The first field has reciprocal translates and the
other three satisfy the adjacency relation on a path.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Contour Inversion

def chain : Bonds (Fin 4) where
  neighbors := ![{1},{0,2},{1,3},{2}]
  symmetric := by decide

def active : Finset (Fin 4) := {1,2,3}

theorem chain_product (f : Fin 4 → ℂ → ℂ) (t : ℂ) :
    (fun i => chain.product f i t) =
      ![f 1 t, f 0 t*f 2 t, f 1 t*f 3 t, f 2 t] := by
  ext i : 1
  fin_cases i <;> simp [chain,Bonds.product]

theorem chain_around (A : Fin 4 → ℂ) :
    chain.around A = ![A 1, A 0+A 2, A 1+A 3, A 2] := by
  ext i : 1
  fin_cases i <;> simp [chain,Bonds.around]

theorem chain_dot (A B : Fin 4 → ℂ) :
    chain.dot A B = A 0 * B 1 + A 1 * B 0 + A 2 * (B 1+B 3) + (A 1+A 3) * B 2 := by
  rw [Bonds.dot,chain_around]
  simp [Fin.sum_univ_succ]
  ring

variable {n : ℕ} {t : ℂ}

def drive (n : ℕ) (t : ℂ) := parityFactor n * scale t ^ (2*n)

theorem drive_reciprocal (hs : scale (t+1/2) ≠ 0) (n : ℕ) :
    drive n (t-1/2)*drive n (t+1/2) = 1 := by
  rw [drive,drive,mul_mul_mul_comm, parityFactor_sq, one_mul, show t-1/2 = t+1/2-1 by ring, scale_shift,
    Even.neg_pow (even_two_mul _),inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hs)]

namespace Level

variable (L : Level n) (β : Bulk ell)

def field : Fin 4 → ℂ → ℂ := ![drive n,L.B β,fun t => -L.z t,fun t => -L.C β t]

def recurrence : Recurrence (Fin 4) := ⟨chain,active,1/2,L.field β⟩

theorem recurrence_X (t : ℂ) :
    (fun i => (L.recurrence β).X i t) =
      ![L.B β t,-(drive n t * L.z t),-(L.B β t * L.C β t),-L.z t] := by
  change (fun i => chain.product (L.field β) i t) = _
  rw [chain_product]
  simp [field]

theorem on_axis (hn : 0 < n) (h : t.re = 0) (i : Fin 4)
    (hi : i ∈ active) :
    (L.recurrence β).plus i t * (L.recurrence β).minus i t = 1 - (L.recurrence β).X i t := by
  have ht : t ∈ strip := by simp [strip,h]
  have h₁ := L.B_shift β h
  rw [L.first_strip hn ht] at h₁
  have h₂ := L.second_strip hn (t := t) (by norm_num [h])
  rw [← L.BC β ht] at h₂
  have h₃ := L.C_shift β (t := t) (by norm_num [h])
  rw [congrFun (L.recurrence_X β t) i]
  fin_cases i <;> simp [active] at hi
  all_goals simp [Recurrence.minus,Recurrence.plus,recurrence,field,drive,-one_div,h₁,h₂,h₃]

end Level

end Quench.Potts.Three.Spectral
end
