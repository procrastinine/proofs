module

public import Quench.FK.Mesh

/-!
# An exact thermal trace on the cut graph

A product of arbitrary matrix elements weights the colours on the two
sides of every cut. Gluing all cuts gives the partition function. After
normalization the trace is therefore the random-cluster mean of the
test which splits exactly those cuts.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK.Mesh

open Potts Matrix
variable {k n : ℕ} {J C : Type*}

def seam (k n : ℕ) (J : Type*) : Fin k × J → Vertex k n J × Vertex k n J
  | (i,j) => ((i,Fin.last (n+1),j), (finRotate k i,0,j))

def periodic (k n : ℕ) (J : Type*) [Fintype J] : Setoid (Vertex k n J) :=
  links (seam k n J) univ

def tensor (Y : Fin k → Matrix (J → C) (J → C) ℝ) :
    Matrix (Fin k × J → C) (Fin k × J → C) ℝ :=
  fun a b => ∏ i, Y i (fun j => a (i,j)) (fun j => b (i,j))

def insertion (n : ℕ) (Y : Fin k → Matrix (J → C) (J → C) ℝ) :=
  cutValue (seam k n J) (tensor Y)

variable [Fintype J] [DecidableEq C]

theorem tensor_id :
    tensor (fun _ : Fin k => (1 : Matrix (J → C) (J → C) ℝ)) = 1 := by
  ext a b
  unfold tensor
  by_cases h : a = b
  · subst a
    simp
  · rw [Matrix.one_apply, ite_eq_right h]
    obtain ⟨⟨i,j⟩,hne⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (by
      have hh : (fun j => a (i,j)) ≠ (fun j => b (i,j)) := fun he => hne (congrFun he j)
      simp [hh])

theorem insertion_id (c : Vertex k n J → C) :
    insertion n (fun _ => 1) c = if periodic k n J ≤ Setoid.ker c then 1 else 0 := by
  rw [insertion, tensor_id, cut_identity]
  rfl

variable [Fintype C] [DecidableEq J] (M : Mesh k n J)

def amplitude (Y : Fin k → Matrix (J → C) (J → C) ℝ) :=
  trace (ringProduct fun i => M.transfer C i * Y i)

def ratio (Y : Fin k → Matrix (J → C) (J → C) ℝ) :=
  M.amplitude Y / M.amplitude (fun _ : Fin k => (1 : Matrix (J → C) (J → C) ℝ))

variable [Nonempty C]

theorem amplitude_eq (hk : 0 < k) (Y : Fin k → Matrix (J → C) (J → C) ℝ) :
    M.amplitude Y = M.scale * (M.model C).spinTotal ⊥ univ (insertion n Y) := by
  simp only [amplitude, Mesh.transfer]
  rw [Strip.trace_strips hk, Model.spinTotal,
    colour_eq_bot, mul_sum, ← Equiv.sum_comp (rows k n J C).symm]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_assoc, ← M.weights]
  simp only [Equiv.apply_symm_apply]
  rfl

theorem amplitude_id (hk : 0 < k) :
    M.amplitude (fun _ : Fin k => (1 : Matrix (J → C) (J → C) ℝ)) =
      M.scale * (M.model C).Z (periodic k n J) univ := by
  rw [M.amplitude_eq hk, ← Model.spin_partition (C := C) _ _ _ rfl]
  have he := Model.impose (M.model C) ⊥ univ (periodic k n J) (fun _ : Vertex k n J → C => 1)
  simp only [bot_sup_eq] at he
  rw [← he]
  exact congrArg (M.scale * ·) (congrArg ((M.model C).spinTotal ⊥ univ) (funext insertion_id))

theorem ratio_eq (hk : 0 < k) (Y : Fin k → Matrix (J → C) (J → C) ℝ) :
    M.ratio Y = (M.model C).mean (periodic k n J) univ
      (fun ω => splitTest (links M.ends ω) (periodic k n J) (insertion n Y)) := by
  rw [ratio, M.amplitude_eq hk, M.amplitude_eq hk, mul_div_mul_left _ _ M.scale_pos.ne',
    insertion, insertion, tensor_id, Model.matrix_insertion _ _ _ rfl]
  simp only [bot_sup_eq]
  rfl

end Quench.FK.Mesh
