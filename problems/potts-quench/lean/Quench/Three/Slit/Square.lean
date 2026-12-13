module

public import Quench.Three.Slit.Local
public import Mathlib.Data.Int.Interval

/-!
# A square chart with a slit of deleted bonds

We work inside a finite grid that can contain more vertices and bonds.
The coordinate map is required to be injective only inside the chosen
square. The free-boundary model keeps all its horizontal bonds and
all vertical bonds except those crossing the positive horizontal ray
immediately above the origin.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Slit

open FK

def I (n : ℤ) := Icc (-n) n
def J (n : ℤ) := Ico (-n) n

def horizontalSites (n : ℤ) := J n ×ˢ I n
def deleted (i j : ℤ) : Prop := 0 < i ∧ j = 0
def verticalSites (n : ℤ) := (I n ×ˢ J n).filter fun p => ¬deleted p.1 p.2

variable {n i j : ℤ}

@[simp] theorem mem_I : i ∈ I n ↔ -n ≤ i ∧ i ≤ n := mem_Icc
@[simp] theorem mem_J : i ∈ J n ↔ -n ≤ i ∧ i < n := mem_Ico

theorem J_start (h : i ∈ J n) : i ∈ I n := by
  simp only [mem_I,mem_J] at *
  omega

theorem J_end (h : i ∈ J n) : i+1 ∈ I n := by
  simp only [mem_I,mem_J] at *
  omega

theorem horizontal_mem : (i,j) ∈ horizontalSites n ↔ i ∈ J n ∧ j ∈ I n := mem_product

theorem vertical_mem : (i,j) ∈ verticalSites n ↔ i ∈ I n ∧ j ∈ J n ∧ ¬deleted i j := by
  rw [verticalSites,mem_filter,mem_product,and_assoc]

theorem corner_h (p : ℤ × ℤ) (h : p ∈ horizontalSites n) : p ∈ I n ×ˢ I n :=
  mem_product.mpr ⟨J_start (mem_product.mp h).1, (mem_product.mp h).2⟩

theorem corner_v (p : ℤ × ℤ) (h : p ∈ verticalSites n) : p ∈ I n ×ˢ I n := by
  obtain ⟨⟨hi,hj⟩,_⟩ := (and_congr_left' mem_product).mp (mem_filter.mp h)
  exact mem_product.mpr ⟨hi,J_start hj⟩

structure Chart {V : Type*} (G : Grid V) (n : ℤ) where
  pos : 0 < n
  site : ℤ → ℤ → V
  inj : Set.InjOn (fun p : ℤ × ℤ => site p.1 p.2) ↑(I n ×ˢ I n)
  right : ∀ i ∈ J n, ∀ j ∈ I n, G.right (site i j) = site (i+1) j
  up : ∀ i ∈ I n, ∀ j ∈ J n, G.up (site i j) = site i (j+1)

namespace Chart

variable {V : Type*} {G : Grid V} (S : Chart G n)

include S in
theorem origin : 0 ∈ I n := by rw [mem_I]; have := S.pos; omega

include S in
theorem lower : -n ∈ I n := by rw [mem_I]; have := S.pos; omega

include S in
theorem upper : n ∈ I n := by rw [mem_I]; have := S.pos; omega

def coord := Function.invFunOn (fun p : ℤ × ℤ => S.site p.1 p.2) ↑(I n ×ˢ I n)

theorem coord_site (hi : i ∈ I n) (hj : j ∈ I n) :
    S.coord (S.site i j) = (i,j) :=
  S.inj.leftInvOn_invFunOn (show (i,j) ∈ I n ×ˢ I n from mem_product.mpr ⟨hi,hj⟩)

def key (b : Bool) (p : ℤ × ℤ) := (S.site p.1 p.2,b)

theorem key_inj (b : Bool) {L : Finset (ℤ × ℤ)} (h : ∀ p ∈ L, p ∈ I n ×ˢ I n) :
    Set.InjOn (S.key b) ↑L :=
  fun p hp q hq he => S.inj (h p hp) (h q hq) (congrArg Prod.fst he)

variable [DecidableEq V]

def edges := (horizontalSites n).image (S.key false) ∪ (verticalSites n).image (S.key true)

theorem disjoint : Disjoint ((horizontalSites n).image (S.key false))
    ((verticalSites n).image (S.key true)) := by
  rw [Finset.disjoint_left]
  intro e he hf
  obtain ⟨p,_,rfl⟩ := mem_image.mp he
  obtain ⟨q,_,h⟩ := mem_image.mp hf
  exact (by decide : true ≠ false) (congrArg Prod.snd h)

def colour (s : V → Colour) (i j : ℤ) := s (S.site i j)

def H (s : V → Colour) (p : ℤ × ℤ) :=
  W (S.colour s (p.1+1) p.2 - S.colour s p.1 p.2)

def U (s : V → Colour) (p : ℤ × ℤ) :=
  S.colour s p.1 (p.2+1) - S.colour s p.1 p.2

theorem spin_weight (s : V → Colour) :
    (G.model Colour).spinWeight S.edges s =
      (∏ p ∈ horizontalSites n, S.H s p) * ∏ p ∈ verticalSites n, W (S.U s p) := by
  rw [Grid.weight,edges,prod_union S.disjoint,prod_image (S.key_inj false corner_h),
    prod_image (S.key_inj true corner_v)]
  congr 1
  · refine prod_congr rfl ?_
    rintro ⟨i,j⟩ h
    obtain ⟨hi,hj⟩ := horizontal_mem.mp h
    change Grid.W _ (s (G.right (S.site i j))) = W (S.colour s (i+1) j - S.colour s i j)
    rw [S.right _ hi _ hj,W_eq]
    rfl
  refine prod_congr rfl ?_
  rintro ⟨i,j⟩ h
  obtain ⟨hi,hj,_⟩ := vertical_mem.mp h
  change Grid.W _ (s (G.up (S.site i j))) = W (S.colour s i (j+1) - S.colour s i j)
  rw [S.up _ hi _ hj,W_eq]
  rfl

end Chart

end Quench.Potts.Three.Slit
