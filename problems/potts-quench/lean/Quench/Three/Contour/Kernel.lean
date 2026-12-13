module

public import Quench.Three.Contour.Atoms
public import Quench.Three.Contour.DilogClass

/-!
# A primitive for each pair of factors

A unit paired with a linear factor uses a divided difference.
For two distinct linear factors the coordinate (z−b)/(a−b)
changes the integral into the logarithmic dilogarithm. Its endpoint
correction records the logarithms at the two roots.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology Complex
namespace Quench.Potts.Contour

open Set

namespace Atom

variable {U : Set ℂ} {z w a b A B A' B' : ℂ}

def Valid : Atom U → ℂ → ℂ → Prop
  | unit u _, z, A => A = u z
  | root a _, z, A => exp A = z-a

def Separate (F G : Atom U) := ∀ z ∈ U, F.value z = 0 → G.value z ≠ 0

theorem principal_valid (F : Atom U) (h : F.value z ≠ 0) :
    F.Valid z (F.principal z) := by
  cases F with
  | unit => rfl
  | root => exact exp_log h

theorem valid_exp {F : Atom U} (h : F.Valid z A) : exp A = F.value z := by
  cases F with
  | unit => exact congrArg exp h
  | root => exact h

theorem branch_valid (F : Atom U) (hz : z ∈ U) (h : F.value z ≠ 0) :
    ∀ᶠ w in 𝓝 z, F.Valid w (F.branch z w) := by
  cases F with
  | unit => exact .of_forall fun _ => rfl
  | root a ha => exact ((root a ha).branch_lifts hz h).lifts

theorem root_separate {ha : a ∈ U} {hb : b ∈ U} (h : Separate (root a ha) (root b hb)) :
    a ≠ b := sub_ne_zero.mp (h a ha (sub_self _))

def kernel (o : ℂ) : Atom U → Atom U → ℂ → ℂ → ℂ → Cylinder
  | unit u _,unit v _,z,_,_ => res (wedgeIntegral o z (fun x => u x * deriv v x))
  | root a _,unit v _,z,A,_ => res (A*(v z-v a)-wedgeIntegral o z (dslope v a))
  | unit u _,root b _,z,_,B => res (wedgeIntegral o z (dslope u b)+u b*B)
  | root a _,root b _,z,A,B =>
    J ((z-b)/(a-b)) (A-log (b-a)) (B-log (a-b)) + res (log (b-a)*B)

theorem linear_first (hab : a ≠ b) (h : exp A = z-a) :
    exp (A-log (b-a)) = 1-(z-b)/(a-b) := by
  rw [exp_sub,h,exp_log (sub_ne_zero.mpr hab.symm),
    show b-a = -(a-b) by ring,div_neg]
  field_simp [sub_ne_zero.mpr hab]
  ring

theorem linear_second (hab : a ≠ b) (h : exp B = z-b) :
    exp (B-log (a-b)) = (z-b)/(a-b) := by
  rw [exp_sub,h,exp_log (sub_ne_zero.mpr hab)]

theorem kernel_change (o : ℂ) {F G : Atom U} (hs : Separate F G)
    (ha : F.Valid z A) (hb : G.Valid z B) (ha' : F.Valid z A') (hb' : G.Valid z B') :
    kernel o F G z A' B' = kernel o F G z A B +
      res ((A'-A)*(B-G.principal F.anchor) + (B'-B)*F.principal G.anchor) := by
  cases F with
  | unit u hu =>
    cases G with
    | unit v hv => simp [Valid] at *; simp [ha,ha',hb,hb']
    | root b hb₀ =>
      change A = u z at ha
      change A' = u z at ha'
      rw [kernel,kernel,ha,ha', ← map_add]
      simp only [principal,anchor]
      congr 1
      ring
  | root a ha₀ =>
    cases G with
    | unit v hv =>
      change B = v z at hb
      change B' = v z at hb'
      rw [kernel,kernel,hb,hb', ← map_add]
      simp only [principal,anchor]
      congr 1
      ring
    | root b hb₀ =>
      have hn := root_separate hs
      rw [kernel,kernel,J_change (linear_first hn ha) (linear_second hn hb)
        (linear_first hn ha') (linear_second hn hb'),add_assoc,add_assoc,
        ← map_add,← map_add]
      simp only [principal,anchor]
      congr 2
      ring

end Atom

end Quench.Potts.Contour
end
