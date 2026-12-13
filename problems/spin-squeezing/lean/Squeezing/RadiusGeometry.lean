module

public import Squeezing.RadiusCells

@[expose] public section

/-!
# A core of each local torus and its distance from the boundary
-/

noncomputable section
namespace Squeezing.Radius
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Conjecture Exchange CollectiveTraces QuarticThermal
open scoped InnerProductSpace

variable {N : ℕ} {A B W : Mat N} {d F K Δ : ℝ} {S : Single}

namespace Cells
open GraphEnergy.Torus (Point step step_neg interval interval_size point_card)
variable {D L s M R n u k : ℕ}


def inside (f : Fin n ≃ Sites D M s) (R m : ℕ) (i : Fin n) :=
  ∀ l, m*R ≤ ((f i).1 l).val ∧ ((f i).1 l).val + m*R < M

theorem inside_nested (f : Fin n ≃ Sites D M s) (R m : ℕ) (i : Fin n)
    (h : inside f R (m+1) i) : inside f R m i := by
  intro l
  have hh := h l
  rw [Nat.succ_mul] at hh
  omega

variable [NeZero s] [NeZero u]

def tileSide (u : ℕ) := 16*u

instance tile_ne : NeZero (tileSide u) := ⟨(Nat.mul_pos (by decide : 0 < 16) (NeZero.pos u)).ne'⟩

theorem tile_large (u : ℕ) : u ≤ tileSide u := by unfold tileSide; omega

def core (f : Fin n ≃ Sites D (tileSide u) s) :=
  Finset.univ.image (tile f (labels D u s) (tile_large u) ((fun _ => Fin.ofNat (tileSide u) (6*u)),0))

theorem core_size (f : Fin n ≃ Sites D (tileSide u) s) :
    (core f).card = slots D u s := by
  rw [core,Finset.card_image_of_injective _ (Function.Embedding.injective _),
    Finset.card_univ,Fintype.card_fin]

theorem core_val (f : Fin n ≃ Sites D (tileSide u) s) {j : Fin n} (hj : j ∈ core f)
    (l : Fin D) : 6*u ≤ ((f j).1 l).val ∧ ((f j).1 l).val < 7*u := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
  rw [tile_at]
  let x := (labels D u s i).1 l
  change 6*u ≤ ((Fin.ofNat (tileSide u) (6*u) : Fin (tileSide u)) + Fin.castLE (tile_large u) x).val ∧
    ((Fin.ofNat (tileSide u) (6*u) : Fin (tileSide u)) + Fin.castLE (tile_large u) x).val < 7*u
  have hv : ((Fin.ofNat (tileSide u) (6*u):Fin (tileSide u))).val = 6*u := by
    rw [Fin.ofNat_eq_cast,Fin.val_natCast,Nat.mod_eq_of_lt]
    unfold tileSide
    have := x.isLt
    omega
  have hx := x.isLt
  rw [Fin.val_add_eq_of_add_lt (by rw [hv,Fin.val_castLE]; unfold tileSide; omega),
    hv,Fin.val_castLE]
  omega

theorem core_inside [NeZero k] [NeZero R]
    (f : Fin n ≃ Sites D (tileSide (k*R)) s) (j : Fin n) (hj : j ∈ core f) :
    inside f R (3*k+2) j := by
  have hR : R ≤ k*R := Nat.le_mul_of_pos_left R (NeZero.pos k)
  intro l
  have hx := core_val f hj l
  unfold tileSide
  rw [Nat.add_mul,Nat.mul_assoc]
  omega

variable [NeZero L]

theorem box_distance (e : Fin N ≃ Sites D L s) (f : Fin n ≃ Sites D (tileSide u) s)
    (h : tileSide u ≤ L) {c j : Fin N} (hj : j ∈ boxes e f h (core f) c) :
    dist (e j) (e c) ≤ 7*u := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
  rw [tile_at]
  refine dist_le.mpr fun l => ?_
  change step ((e c).1 l + Fin.castLE h ((f i).1 l) - (e c).1 l) ≤ 7*u
  rw [add_sub_cancel_left]
  exact (min_le_left _ _).trans (core_val f hi l).2.le

theorem box_far (e : Fin N ≃ Sites D L s) (f : Fin n ≃ Sites D (tileSide u) s)
    (h : tileSide u ≤ L) {c j i : Fin N} (hc : c ∉ near e (12*u) i)
    (hj : j ∈ boxes e f h (core f) c) :
    5*u < dist (e i) (e j) := by
  have hh : ¬dist (e i) (e c) ≤ 12*u := fun hd =>
    hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩)
  have ht := dist_triangle (e i) (e j) (e c)
  have hu := box_distance e f h hj
  omega

theorem near_boxes (e : Fin N ≃ Sites D L s) (u : ℕ) [NeZero u] (i : Fin N) :
    ((near e (12*u) i).card:ℝ) ≤ 48^D*(slots D u s:ℝ) := by
  have := NeZero.pos u
  refine (near_bound e (r:=12*u) (by positivity) i).trans_eq ?_
  rw [slots]
  push_cast
  rw [←mul_assoc,mul_pow]
  ring

end Cells
end Squeezing.Radius
