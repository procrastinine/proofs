module

public import Quench.FK.Local

/-!
# Open ends of a two-strip mesh

Instead of tracing over both ends, fix one spin configuration on each
outer row. Gluing at the common boundary gives the ordinary heat
matrix element on this mesh. Inserting a local matrix there changes
only the identifications on the support.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK.Mesh

open Potts Matrix
variable {n : ℕ} {I J C X : Type*}

def middle (n : ℕ) (j : J) : Vertex 2 n J × Vertex 2 n J :=
  ((0,Fin.last (n+1),j), (1,0,j))

def outside (n : ℕ) : Bool × J → Vertex 2 n J
  | (true,j) => (0,0,j)
  | (false,j) => (1,Fin.last (n+1),j)

def pattern (x y : J → C) : Bool × J → C
  | (true,j) => x j
  | (false,j) => y j

theorem compatible [Fintype J] [DecidableEq J] [Fintype I]
    (ι : I → J) (x y : J → C) :
    ∃ c : Vertex 2 n J → C, rest (middle n) ι ⊔ active (middle n) ι ≤ Setoid.ker c ∧
      c ∘ outside n = pattern x y := by
  let c : Vertex 2 n J → C := fun v =>
    if v.1 = 1 ∧ v.2.1 = Fin.last (n+1) then y v.2.2 else x v.2.2
  have hn : (0 : Fin (n+2)) ≠ Fin.last (n+1) := by
    intro h
    have := congrArg Fin.val h
    simp at this
  refine ⟨c, ?_, ?_⟩
  · rw [full]
    exact links_le.mpr fun j _ => by simp [Setoid.ker_def, middle, c, hn]
  · funext ⟨b,j⟩
    cases b <;> simp [outside, pattern, c]

def close [DecidableEq X] (x y : X) : Matrix X X ℝ :=
  fun i j => δ i y * δ j x

theorem trace_close [Fintype X] [DecidableEq X] (A : Matrix X X ℝ) (x y : X) :
    trace (A * close x y) = A x y := by
  simp [Matrix.trace, Matrix.mul_apply, close, δ, mul_ite]

theorem ringProduct_two {R : Type*} [Monoid R] (f : Fin 2 → R) :
    ringProduct f = f 0 * f 1 := by
  simp [ringProduct, List.ofFn_succ]

variable [Fintype J] [DecidableEq C]

theorem pins_rows (x y : J → C) (c : Vertex 2 n J → C) :
    pins (outside n) (pattern x y) c =
      δ (fun j => c (1,Fin.last (n+1),j)) y * δ (fun j => c (0,0,j)) x := by
  have he : c ∘ outside n = pattern x y ↔
      (fun j => c (1,Fin.last (n+1),j)) = y ∧ (fun j => c (0,0,j)) = x := by
    refine ⟨fun h => ⟨funext fun j => congrFun h (false,j),
      funext fun j => congrFun h (true,j)⟩, ?_⟩
    rintro ⟨ha,hb⟩
    funext ⟨b,j⟩
    cases b
    · exact congrFun ha j
    · exact congrFun hb j
  simp only [pins, δ, he, ite_and, ite_mul, one_mul, zero_mul]

theorem insertion_close (Y : Matrix (J → C) (J → C) ℝ) (x y : J → C)
    (c : Vertex 2 n J → C) :
    insertion n ![Y, close x y] c =
      pins (outside n) (pattern x y) c * cutValue (middle n) Y c := by
  rw [pins_rows, mul_comm]
  simp [insertion, cutValue, tensor, Fin.prod_univ_two, seam, middle, close]

variable [Fintype C] [Nonempty C] [DecidableEq J] (M : Mesh 2 n J)

theorem open_eq (Y : Matrix (J → C) (J → C) ℝ) (x y : J → C) :
    (M.transfer C 0 * Y * M.transfer C 1) x y =
      M.scale * (M.model C).spinTotal ⊥ univ
        (fun c => pins (outside n) (pattern x y) c * cutValue (middle n) Y c) := by
  have h := M.amplitude_eq (by decide : 0 < 2) ![Y, close x y]
  rw [amplitude, ringProduct_two, ← Matrix.mul_assoc, funext (insertion_close Y x y)] at h
  exact (trace_close _ x y).symm.trans h

theorem open_id [Fintype I] (ι : I → J) (x y : J → C) :
    (M.transfer C 0 * M.transfer C 1) x y =
      M.scale * (M.model C).spinTotal (rest (middle n) ι ⊔ active (middle n) ι) univ
        (pins (outside n) (pattern x y)) := by
  have h := M.open_eq 1 x y
  rw [mul_one] at h
  rw [h, full]
  have he := Model.impose (M.model C) ⊥ univ (links (middle n) univ)
    (pins (outside n) (pattern x y))
  rw [bot_sup_eq] at he
  rw [← he]
  simp only [cut_identity, mul_ite, mul_one, mul_zero]

theorem open_local [Fintype I] (ι : I → J) (Y : Matrix (I → C) (I → C) ℝ) (x y : J → C) :
    (M.transfer C 0 * extend ι Y * M.transfer C 1) x y =
      M.scale * (M.model C).spinTotal (rest (middle n) ι) univ
        (fun c => pins (outside n) (pattern x y) c * cutValue (middle n ∘ ι) Y c) := by
  rw [M.open_eq, local_total, bot_sup_eq]

end Quench.FK.Mesh
