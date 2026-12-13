module

public import Quench.Three.Slit.Square
public import Quench.Potts.Torus.SquareGrid

/-!
# Slit squares embedded in the oblique torus

A step in either ordinary lattice direction changes the parity of an
even vertex. The new coordinates are obtained by dividing the sum and
difference of the ordinary coordinates by two, with the integer floor.
The map is injective on the entire square whenever twice its radius
is less than the shorter period.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.SpinTorus

open Three.Slit

variable {m n : ℕ} [NeZero m] [NeZero n]

def coordinate (n : ℕ) [NeZero n] (z : ℤ) := z • (1 : Fin n)

theorem coordinate_add (n : ℕ) [NeZero n] (z : ℤ) :
    coordinate n (z+1) = coordinate n z + 1 := by simp [coordinate,add_zsmul]

theorem coordinate_sub (n : ℕ) [NeZero n] (z : ℤ) :
    coordinate n (z-1) = coordinate n z - 1 := by rw [coordinate,coordinate,sub_zsmul,one_zsmul,sub_eq_add_neg]

open scoped Fin.NatCast in
theorem coordinate_nat (n : ℕ) [NeZero n] (k : ℕ) :
    coordinate n k = Fin.ofNat n k := by
  rw [coordinate,natCast_zsmul,nsmul_one]
  rfl

theorem coordinate_val {z : ℤ} (hz : 0 ≤ z) (hn : z < n) :
    ((coordinate n z).val : ℤ) = z := by
  have he := coordinate_nat n z.toNat
  rw [Int.toNat_of_nonneg hz] at he
  rw [he]
  change (↑(z.toNat % n) : ℤ) = z
  rw [Nat.mod_eq_of_lt (by omega),Int.toNat_of_nonneg hz]

theorem coordinate_inj {x y l : ℤ} (hl : 2*l < n) (hx : -l ≤ x ∧ x ≤ l)
    (hy : -l ≤ y ∧ y ≤ l) (he : coordinate n x = coordinate n y) : x = y := by
  have h : coordinate n (x+l) = coordinate n (y+l) := by
    simp only [coordinate,add_zsmul] at he ⊢
    rw [he]
  have hv := congrArg (fun t : Fin n => (t.val : ℤ)) h
  rw [coordinate_val (by omega) (by omega),coordinate_val (by omega) (by omega)] at hv
  omega

def location (m n : ℕ) [NeZero m] [NeZero n] (x y : ℤ) : Vertex m n :=
  if (x+y)%2 = 0 then even (coordinate m ((x-y)/2)) (coordinate n ((x+y)/2))
  else odd (coordinate m ((x-y)/2)) (coordinate n ((x+y)/2))

theorem location_zero (m n : ℕ) [NeZero m] [NeZero n] :
    location m n 0 0 = even 0 0 := by simp [location,coordinate]

theorem location_right (m n : ℕ) [NeZero m] [NeZero n] (x y : ℤ) :
    (grid m n).right (location m n x y) = location m n (x+1) y := by
  by_cases h : (x+y)%2 = 0
  · simp only [location,h,ite_true,ite_eq_right (show ¬(x+1+y)%2 = 0 by omega),
      show (x+1-y)/2 = (x-y)/2 by omega,show (x+1+y)/2 = (x+y)/2 by omega]
    rfl
  simp only [location,ite_eq_right h,ite_eq_left (show (x+1+y)%2 = 0 by omega),
    show (x+1-y)/2 = (x-y)/2+1 by omega,show (x+1+y)/2 = (x+y)/2+1 by omega,
    coordinate_add]
  rfl

theorem location_up (m n : ℕ) [NeZero m] [NeZero n] (x y : ℤ) :
    (grid m n).up (location m n x y) = location m n x (y+1) := by
  by_cases h : (x+y)%2 = 0
  · simp only [location,h,ite_true,ite_eq_right (show ¬(x+(y+1))%2 = 0 by omega),
      show (x-(y+1))/2 = (x-y)/2-1 by omega,show (x+(y+1))/2 = (x+y)/2 by omega,
      coordinate_sub]
    rfl
  simp only [location,ite_eq_right h,ite_eq_left (show (x+(y+1))%2 = 0 by omega),
    show (x-(y+1))/2 = (x-y)/2 by omega,show (x+(y+1))/2 = (x+y)/2+1 by omega,
    coordinate_add]
  rfl

theorem location_inj {l : ℤ} (hm : 2*l < m) (hn : 2*l < n) :
    Set.InjOn (fun p : ℤ × ℤ => location m n p.1 p.2) ↑(I l ×ˢ I l) := by
  rintro ⟨x,y⟩ hx ⟨u,v⟩ hu he
  simp only [mem_coe,mem_product,mem_I] at hx hu
  simp only [location, even, odd] at he
  split_ifs at he <;> simp only [Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false,
    true_and, false_and] at he
  all_goals
    have h₁ := coordinate_inj hm (by omega) (by omega) he.1
    have h₂ := coordinate_inj hn (by omega) (by omega) he.2
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)

def chart {l : ℤ} (hl : 0 < l) (hm : 2*l < m) (hn : 2*l < n) :
    Chart (grid m n) l where
  pos := hl
  site := location m n
  inj := location_inj hm hn
  right := fun i _ j _ => location_right m n i j
  up := fun i _ j _ => location_up m n i j

end Quench.Potts.SpinTorus
