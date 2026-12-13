module

public import Quench.Potts.Columns.BlockSplit

/-!
# Finite propagation for the detector on a periodic subring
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

open Kubo Kubo.Locality NormedSpace
open scoped Matrix.Norms.L2Operator
attribute [local instance 100] LieRing.ofAssociativeRing

def radius (n : ℕ) := (n-1)/2

def centre (n : ℕ) [NeZero n] : Fin n :=
  ⟨radius n, by have := NeZero.pos n; unfold radius; omega⟩

def detector (a t : ℝ) (f : C → ℝ) (i : Fin n) :=
  moved t (a • embed (Ω n) (Twist.site i f))

theorem detector_hermitian (a t : ℝ) (f : C → ℝ) (i : Fin n) :
    (detector a t f i).IsHermitian :=
  moved_hermitian t ((diagonal_hermitian _).smul (by rfl))

variable [NeZero n] [NeZero l] [Nonempty C]

theorem edge_error (f : C → ℝ) (n l : ℕ) [NeZero n] [NeZero l] (t : ℝ) :
    let i := (centre n).castAdd l
    let D := embed (Ω (n+l)) (Twist.site i f)
    ‖⁅hamiltonian C (n+l) - split C n l,moved t D⁆‖ ≤
      16*q C*(‖D‖*(1/2:ℝ)^radius n * Real.exp (16*q C*|t|)) := by
  have hn := NeZero.pos n
  have hl := NeZero.pos l
  have hh : Far ((centre n).castAdd l) (radius n) (head n l) := by
    simp only [Far,head,centre,radius,Fin.val_castAdd,Fin.val_zero]
    omega
  have ht : Far ((centre n).castAdd l) (radius n) (tail n l) := by
    simp only [Far,tail,centre,radius,Fin.val_castAdd,Fin.val_rev,Fin.val_zero]
    omega
  have hs : Far ((centre n).castAdd l) (radius n) (start n l) := by
    simp only [Far,start,centre,radius,Fin.val_castAdd,Fin.val_natAdd,Fin.val_zero]
    omega
  have he : Far ((centre n).castAdd l) (radius n) (finish n l) := by
    simp only [Far,finish,centre,radius,Fin.val_castAdd,Fin.val_natAdd,Fin.val_rev,Fin.val_zero]
    omega
  dsimp only
  rw [split_edges,add_lie,sub_lie,sub_lie]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) (norm_sub_le _ _)).trans ?_)
  refine (add_le_add (add_le_add (edge_cone ht hh f t) (edge_cone ht hs f t))
    (add_le_add (edge_cone he hs f t) (edge_cone he hh f t))).trans ?_
  have : 0 ≤ q C := Nat.cast_nonneg _
  rw [show ∀ x y z : ℝ, 2*q C*x*y*z+2*q C*x*y*z+(2*q C*x*y*z+2*q C*x*y*z) =
      8*q C*(x*y*z) from fun x y z => by ring]
  gcongr
  norm_num

theorem subring_error (f : C → ℝ) (n l : ℕ) [NeZero n] [NeZero l] (t : ℝ) :
    let i := (centre n).castAdd l
    let D := embed (Ω (n+l)) (Twist.site i f)
    ‖moved t D - front l (moved t (embed (Ω n) (Twist.site (centre n) f)))‖ ≤
      ‖D‖*(1/2:ℝ)^radius n * Real.exp (16*q C*|t|) := by
  have hb (s : ℝ) := edge_error f n l s
  simp only [moved_eq] at hb ⊢
  have hh := compare_bound (split_hermitian C n l) (by positivity :
    0 ≤ ‖embed (Ω (n+l)) (Twist.site ((centre n).castAdd l) f)‖*(1/2:ℝ)^radius n) hb t
  rw [split,← front_spin, evolve_join,front_spin] at hh
  exact hh

theorem locality {F : ℝ} (hF : 0 ≤ F) {f : C → ℝ} (hf : ∀ c, |f c| ≤ F)
    (n l : ℕ) [NeZero n] [NeZero l] (a t : ℝ) :
    ‖detector a t f ((centre n).castAdd l) - front l (detector a t f (centre n))‖ ≤
      |a| * (F * (1/2:ℝ)^radius n * Real.exp (16*q C*|t|)) := by
  rw [detector,detector,moved_smul,moved_smul,front_real,← smul_sub,norm_smul,
    Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ((subring_error f n l t).trans ?_) (abs_nonneg a)
  have hh : ‖embed (Ω (n+l)) (Twist.site ((centre n).castAdd l) f)‖ ≤ F :=
    factor_norm hF fun x => hf _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (by positivity))
    (Real.exp_pos _).le

end Quench.Potts.Spatial.Slab
end
