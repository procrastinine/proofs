module

public import Quench.Potts.Columns.BlockTerms

/-!
# Four boundary terms compare a ring with two periodic pieces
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

variable (C) in
def split (n l : ℕ) := front l (hamiltonian C n) + back n (hamiltonian C l)

variable (C) in
theorem split_hermitian (n l : ℕ) : (split C n l).IsHermitian :=
  (join_hermitian (hermitian C n) isHermitian_one).add
    (join_hermitian isHermitian_one (hermitian C l))

variable (C) in
theorem difference (n l : ℕ) :
    hamiltonian C (n+l) - split C n l =
      (∑ i : Fin n, (edge C (i.castAdd l) ((finRotate n i).castAdd l) -
        edge C (i.castAdd l) (finRotate (n+l) (i.castAdd l)))) +
      ∑ i : Fin l, (edge C (i.natAdd n) ((finRotate l i).natAdd n) -
        edge C (i.natAdd n) (finRotate (n+l) (i.natAdd n))) := by
  have hf : front l (hamiltonian C n) =
      (2*n:ℝ) • (1 : Op (n+l)) -
      ((∑ i : Fin n, Locality.flip C (i.castAdd l)) +
      ∑ i : Fin n, edge C (i.castAdd l) ((finRotate n i).castAdd l)) := by
    have ht := congrArg (frontAlg C n l) (hamiltonian_parts C n)
    rw [map_sub,map_add,map_sum,map_sum] at ht
    refine ht.trans ?_
    change front l ((2*n:ℝ) • (1 : Op n)) -
      ((∑ i : Fin n, front l (Locality.flip C i)) +
        ∑ i : Fin n, front l (edge C i (finRotate n i))) = _
    simp only [front_real,show front l (1 : Op n) = 1 from split_one n l,
      front_flip,front_edge]
  have hb : back n (hamiltonian C l) =
      (2*l:ℝ) • (1 : Op (n+l)) -
      ((∑ i : Fin l, Locality.flip C (i.natAdd n)) +
      ∑ i : Fin l, edge C (i.natAdd n) ((finRotate l i).natAdd n)) := by
    have ht := congrArg (backAlg C n l) (hamiltonian_parts C l)
    rw [map_sub,map_add,map_sum,map_sum] at ht
    refine ht.trans ?_
    change back n ((2*l:ℝ) • (1 : Op l)) -
      ((∑ i : Fin l, back n (Locality.flip C i)) +
        ∑ i : Fin l, back n (edge C i (finRotate l i))) = _
    simp only [back_real,show back n (1 : Op l) = 1 from split_one n l,
      back_flip,back_edge]
  rw [split,hf,hb,hamiltonian_parts,Fin.sum_univ_add (f := Locality.flip C),
    Fin.sum_univ_add (f := fun i => edge C i (finRotate (n+l) i)),
    Nat.cast_add,mul_add,add_smul,sum_sub_distrib,sum_sub_distrib]
  abel

variable [NeZero n] [NeZero l]

def head (n l : ℕ) [NeZero n] := (0 : Fin n).castAdd l
def tail (n l : ℕ) [NeZero n] := (0 : Fin n).rev.castAdd l
def start (n l : ℕ) [NeZero l] := (0 : Fin l).natAdd n
def finish (n l : ℕ) [NeZero l] := (0 : Fin l).rev.natAdd n

theorem rotate_last (n : ℕ) [NeZero n] : finRotate n (0 : Fin n).rev = 0 := by
  have h := rotate_steps (0 : Fin n).rev
  simp only [Fin.val_rev,Fin.val_zero] at h
  apply Fin.ext
  simp only [Fin.val_zero]
  omega

theorem rotate_tail (n l : ℕ) [NeZero n] [NeZero l] :
    finRotate (n+l) (tail n l) = start n l := by
  have h := rotate_steps (tail n l)
  apply Fin.ext
  simp only [tail,start,Fin.val_castAdd,Fin.val_natAdd,Fin.val_rev,Fin.val_zero] at *
  have := NeZero.pos n
  have := NeZero.pos l
  omega

theorem rotate_finish (n l : ℕ) [NeZero n] [NeZero l] :
    finRotate (n+l) (finish n l) = head n l := by
  have h := rotate_steps (finish n l)
  apply Fin.ext
  simp only [finish,head,Fin.val_castAdd,Fin.val_natAdd,Fin.val_rev,Fin.val_zero] at *
  omega

variable (C) in
theorem split_edges (n l : ℕ) [NeZero n] [NeZero l] :
    hamiltonian C (n+l) - split C n l =
      (edge C (tail n l) (head n l) - edge C (tail n l) (start n l)) +
      (edge C (finish n l) (start n l) - edge C (finish n l) (head n l)) := by
  rw [difference]
  congr 1
  · rw [sum_eq_single (0 : Fin n).rev]
    · rw [rotate_last, show finRotate (n+l) (Fin.castAdd l (0 : Fin n).rev) = start n l from
        rotate_tail _ _]
      rfl
    · intro i _ hi
      have hs : Fin.castAdd l (finRotate n i) = finRotate (n+l) (i.castAdd l) := by
        have hh := rotate_steps i
        have hg := rotate_steps (i.castAdd l)
        apply Fin.ext
        simp only [Fin.val_castAdd,Ne,Fin.ext_iff,Fin.val_rev,Fin.val_zero] at *
        omega
      rw [hs, sub_self]
    simp
  rw [sum_eq_single (0 : Fin l).rev]
  · rw [rotate_last, show finRotate (n+l) (Fin.natAdd n (0 : Fin l).rev) = head n l from
      rotate_finish _ _]
    rfl
  · intro i _ hi
    have hs : Fin.natAdd n (finRotate l i) = finRotate (n+l) (i.natAdd n) := by
      have hh := rotate_steps i
      have hg := rotate_steps (i.natAdd n)
      apply Fin.ext
      simp only [Fin.val_natAdd,Ne,Fin.ext_iff,Fin.val_rev,Fin.val_zero] at *
      omega
    rw [hs,sub_self]
  simp

end Quench.Potts.Spatial.Slab
end
