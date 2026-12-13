module

public import Quench.Three.Slit.Square

/-!
# Moving a twist in a finite slit square

The twist subtracts one on upward steps directly above a horizontal
ray. A change of variables on that ray moves the twist down by one
row and changes a single horizontal factor. A change on the entire
upper half of the square removes a twist starting outside the left
side.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Slit

open FK

def ray (i j k l : ℤ) : Colour := if i < k ∧ l = j then 1 else 0
def upperMask (j k : ℤ) : Colour := if j < k then 1 else 0
def offset (j : ℤ) : Colour := if 0 ≤ j then 1 else 0

theorem ray_right (i j k l : ℤ) :
    ray i j (k+1) l - ray i j k l = (if (k,l) = (i,j) then 1 else 0 : Colour) := by
  simp only [ray,Prod.mk.injEq]
  split_ifs <;> first | omega | simp_all

theorem ray_down (i j k l : ℤ) : ray i j k (l+1) = ray i (j-1) k l := by
  unfold ray
  split_ifs <;> first | rfl | omega

theorem ray_start (i j k l : ℤ) :
    ray (i-1) j k l - ray i j k l = (if (k,l) = (i,j) then 1 else 0 : Colour) := by
  simp only [ray,Prod.mk.injEq]
  split_ifs <;> first | omega | simp_all

theorem upper_gradient {i n : ℤ} (hi : i ∈ I n) (j l : ℤ) :
    upperMask j (l+1) - upperMask j l = ray (-n-1) j i l := by
  rw [mem_I] at hi
  unfold upperMask ray
  split_ifs <;> first | omega | simp_all

theorem offset_step (i j : ℤ) (h : j ≠ 0 ∨ i < 0) :
    offset j - ray i j 0 0 = offset (j-1) := by
  unfold offset ray
  split_ifs <;> first | omega | simp_all

theorem offset_left (j : ℤ) : upperMask j 0 + offset j = 1 := by
  unfold upperMask offset
  split_ifs <;> first | omega | simp_all

namespace Chart

variable {V : Type*} {G : Grid V} {n : ℤ} (S : Chart G n)

def mask (d : ℤ → ℤ → Colour) (v : V) := d (S.coord v).1 (S.coord v).2

def shift (d : ℤ → ℤ → Colour) : Equiv.Perm (V → Colour) :=
  Equiv.addRight (S.mask d)

theorem shift_colour (d : ℤ → ℤ → Colour) (s : V → Colour)
    {k l : ℤ} (hk : k ∈ I n) (hl : l ∈ I n) :
    S.colour (S.shift d s) k l = S.colour s k l + d k l := by
  change s (S.site k l) + S.mask d (S.site k l) = _
  rw [mask, S.coord_site hk hl]
  rfl

def verticalFactor (i j : ℤ) (s : V → Colour) (p : ℤ × ℤ) :=
  W (S.U s p - ray i j p.1 p.2)

def seam (i j : ℤ) (s : V → Colour) :=
  (∏ p ∈ horizontalSites n, S.H s p) * ∏ p ∈ verticalSites n, S.verticalFactor i j s p

def lowerRay (i j : ℤ) := S.shift (fun k l => -ray i j k l)

theorem lower_colour (i j : ℤ) (s : V → Colour) {k l : ℤ} (hk : k ∈ I n) (hl : l ∈ I n) :
    S.colour (S.lowerRay i j s) k l = S.colour s k l - ray i j k l := by
  rw [lowerRay, S.shift_colour _ _ hk hl, sub_eq_add_neg]

theorem lower_H (i j : ℤ) (s : V → Colour) {p : ℤ × ℤ} (hp : p ∈ horizontalSites n) :
    S.H (S.lowerRay i j s) p =
      W (S.colour s (p.1+1) p.2 - S.colour s p.1 p.2 -
        if p = (i,j) then 1 else 0) := by
  rcases p with ⟨k,l⟩
  obtain ⟨hk,hl⟩ := horizontal_mem.mp hp
  simp only [H, S.lower_colour i j s (J_end hk) hl, S.lower_colour i j s (J_start hk) hl]
  rw [← ray_right]
  congr 1
  abel

theorem lower_vertical (i j : ℤ) (s : V → Colour) :
    (∏ p ∈ verticalSites n, S.verticalFactor i j (S.lowerRay i j s) p) =
      ∏ p ∈ verticalSites n, S.verticalFactor i (j-1) s p := by
  refine prod_congr rfl ?_
  rintro ⟨k,l⟩ hp
  obtain ⟨hk,hl,_⟩ := vertical_mem.mp hp
  simp only [verticalFactor,U, S.lower_colour i j s hk (J_end hl),
    S.lower_colour i j s hk (J_start hl), ray_down]
  congr 1
  abel

def upperShift (j : ℤ) := S.shift (fun _ => upperMask j)

theorem upper_H (j : ℤ) (s : V → Colour) :
    (∏ p ∈ horizontalSites n, S.H (S.upperShift j s) p) =
      ∏ p ∈ horizontalSites n, S.H s p := by
  refine prod_congr rfl ?_
  rintro ⟨k,l⟩ h
  obtain ⟨hk,hl⟩ := horizontal_mem.mp h
  simp only [H,upperShift, S.shift_colour _ _ (J_end hk) hl, S.shift_colour _ _ (J_start hk) hl,
    add_sub_add_right_eq_sub]

variable [DecidableEq V]

theorem upper_seam (j : ℤ) (s : V → Colour) :
    S.seam (-n-1) j (S.upperShift j s) = (G.model Colour).spinWeight S.edges s := by
  rw [seam, S.upper_H, S.spin_weight]
  congr 1
  refine prod_congr rfl ?_
  rintro ⟨k,l⟩ hp
  obtain ⟨hk,hl,_⟩ := vertical_mem.mp hp
  simp only [verticalFactor,U,upperShift, S.shift_colour _ _ hk (J_end hl),
    S.shift_colour _ _ hk (J_start hl), ← upper_gradient hk]
  congr 1
  abel

theorem ordinary {i j : ℤ} (h : i = n ∨ j = n ∨ j = -n-1 ∨ (0 ≤ i ∧ j = 0)) (s : V → Colour) :
    S.seam i j s = (G.model Colour).spinWeight S.edges s := by
  rw [seam,S.spin_weight]
  congr 1
  refine prod_congr rfl ?_
  rintro ⟨k,l⟩ hp
  obtain ⟨hk,hl,hd⟩ := vertical_mem.mp hp
  rw [mem_I] at hk
  rw [mem_J] at hl
  unfold deleted at hd
  have he : ¬(i < k ∧ l = j) := by omega
  simp [verticalFactor,ray,he]

end Chart

end Quench.Potts.Three.Slit
