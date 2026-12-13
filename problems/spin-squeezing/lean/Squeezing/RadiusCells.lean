module

public import Squeezing.RadiusCover
public import Squeezing.RadiusTorus

@[expose] public section

/-!
# Cubic tori with several spins at each lattice point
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


abbrev Sites (D L s : ℕ) := Point D L × Fin s

def slots (D L s : ℕ) := L^D * s

theorem slots_card (e : Fin N ≃ Sites D L s) : N = slots D L s := by
  rw [←Fintype.card_fin N,Fintype.card_congr e,Fintype.card_prod,point_card,
    Fintype.card_fin]
  rfl

def labels (D L s : ℕ) : Fin (slots D L s) ≃ Sites D L s :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_prod,Fintype.card_fin,point_card,Fintype.card_fin]
    rfl)

def dist (x y : Sites D L s) := Finset.univ.sup fun i => step ((x.1 - y.1) i)

theorem dist_le {x y : Sites D L s} {r : ℕ} :
    dist x y ≤ r ↔ ∀ i, step (x.1 i - y.1 i) ≤ r := by
  simp only [dist,Finset.sup_le_iff,Finset.mem_univ,forall_const,Pi.sub_apply]

variable [NeZero L]

theorem step_triangle (x y : Fin L) : step (x-y) ≤ step x + step y := by
  rcases le_total y x with h|h
  · rw [step,Fin.sub_val_of_le h,step,step]
    omega
  rw [←neg_sub y x,step_neg,step,Fin.sub_val_of_le h,step,step]
  omega

theorem dist_triangle (x y z : Sites D L s) : dist x z ≤ dist x y + dist y z := by
  refine dist_le.mpr fun i => ?_
  have h := step_triangle (x.1 i-y.1 i) (z.1 i-y.1 i)
  rw [sub_sub_sub_cancel_right,← neg_sub (y.1 i) (z.1 i),step_neg] at h
  exact h.trans (Nat.add_le_add (dist_le.mp (le_refl (dist x y)) i)
    (dist_le.mp (le_refl (dist y z)) i))

theorem dist_symm (x y : Sites D L s) : dist x y = dist y x := by
  unfold dist
  congr 1
  funext i
  rw [←neg_sub y.1 x.1,Pi.neg_apply,step_neg]

theorem dist_self (x : Sites D L s) : dist x x = 0 := by
  simp [dist,step]

def near (e : Fin N ≃ Sites D L s) (r : ℕ) (i : Fin N) :=
  Finset.univ.filter fun j => dist (e i) (e j) ≤ r

variable [NeZero s]

theorem near_bound (e : Fin N ≃ Sites D L s) {r : ℕ} (hr : 0 < r) (i : Fin N) :
    ((near e r i).card:ℝ) ≤ (4*r:ℝ)^D*s := by
  let S := Fintype.piFinset (fun _ : Fin D => interval L r) ×ˢ (Finset.univ : Finset (Fin s))
  let f := e.trans (Equiv.subLeft (e i))
  have hu : (near e r i).image f ⊆ S := by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun l => ?_,Finset.mem_univ _⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    exact_mod_cast (dist_le.mp (Finset.mem_filter.mp hj).2 l)
  have hh := Finset.card_le_card hu
  rw [Finset.card_image_of_injective _ f.injective] at hh
  simp only [S,Finset.card_product,Fintype.card_piFinset,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin] at hh
  have ht := interval_size L (show (1:ℝ) ≤ r by exact_mod_cast hr)
  exact (show ((near e r i).card:ℝ) ≤ ((interval L r).card:ℝ)^D*s by exact_mod_cast hh).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht D) (by positivity))

def liftSites (h : M ≤ L) : Sites D M s ↪ Sites D L s where
  toFun x := (fun i => Fin.castLE h (x.1 i),x.2)
  inj' := by
    intro x y he
    refine Prod.ext (funext fun i => Fin.ext ?_) (congrArg (fun z : Sites D L s => z.2) he)
    exact congrArg (fun z : Sites D L s => (z.1 i).val) he

def tile (e : Fin N ≃ Sites D L s) (f : Fin n ≃ Sites D M s) (h : M ≤ L)
    (z : Sites D L s) : Fin n ↪ Fin N :=
  f.toEmbedding.trans ((liftSites h).trans ((Equiv.addLeft z).toEmbedding.trans e.symm.toEmbedding))

theorem tile_at (e : Fin N ≃ Sites D L s) (f : Fin n ≃ Sites D M s) (h : M ≤ L)
    (z : Sites D L s) (i : Fin n) :
    e (tile e f h z i) = z + liftSites h (f i) := e.apply_symm_apply _

def boxes (e : Fin N ≃ Sites D L s) (f : Fin n ≃ Sites D M s) (h : M ≤ L)
    (C : Finset (Fin n)) (i : Fin N) := C.image (tile e f h (e i))

theorem boxes_cover (e : Fin N ≃ Sites D L s) (f : Fin n ≃ Sites D M s) (h : M ≤ L)
    (C : Finset (Fin n)) : Cover (boxes e f h C) C.card := by
  intro j
  let g := fun k => e.symm (e j - liftSites h (f k))
  have hg : Function.Injective g := e.symm.injective.comp
    ((Equiv.subLeft (e j)).injective.comp ((liftSites h).injective.comp f.injective))
  have he : (Finset.univ.filter fun i => j ∈ boxes e f h C i) = C.image g := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,boxes,Finset.mem_image]
    refine exists_congr fun k => and_congr_right fun _ => ?_
    rw [←e.injective.eq_iff (a:=tile _ _ _ _ _),tile_at,←e.injective.eq_iff (a:=g k)]
    simp only [g,Equiv.apply_symm_apply]
    constructor
    · intro h'
      rw [←h',add_sub_cancel_right]
    intro h'
    rw [←h',sub_add_cancel]
  rw [he,Finset.card_image_of_injective _ hg]

end Cells
end Squeezing.Radius
