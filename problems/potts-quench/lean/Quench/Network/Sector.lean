module

public import Quench.Network.ChangeBasis

/-!
# Restricting a Fourier vector to one charge
-/

@[expose] public section
noncomputable section

open Finset

namespace Quench.FK.Network.Fourier

open scoped Classical
open Potts Matrix Filter Topology

variable {J E : Type*} {Q : ℕ} [NeZero Q] [Fintype J] [DecidableEq J]
local notation "R" => ZMod Q
local notation "X" => J → R

abbrev Sector (J : Type*) [Fintype J] (s : R) := {k : J → R // total k = s}

variable {s : ZMod Q}

def site (j : J) (s : R) : Sector J s := ⟨Pi.single j s,total_single _ _⟩

omit [NeZero Q] in
theorem inhabited [Nonempty J] (s : R) : Nonempty (Sector J s) :=
  ⟨site (Classical.arbitrary _) s⟩

def extend (v : Sector J s → ℂ) (k : X) := if h : total k = s then v ⟨k,h⟩ else 0

omit [NeZero Q] [DecidableEq J] in
theorem extend_apply (v : Sector J s → ℂ) (k : Sector J s) :
    extend v k.val = v k := by simp [extend,k.property]

theorem sum_sector {f : X → ℂ} (h : ∀ k, total k ≠ s → f k = 0) :
    ∑ k, f k = ∑ k : Sector J s, f k.val := by
  rw [← sum_subtype (univ.filter fun k : X => total k = s) (by simp) f]
  exact (sum_subset (filter_subset _ _) fun k hk he => h k fun h => he (mem_filter.mpr ⟨hk,h⟩)).symm

theorem wave_expansion (v : Sector J s → ℂ) (a : X) :
    (table J Q *ᵥ extend v) a = ∑ k : Sector J s, wave k.val a * v k := by
  rw [mulVec,dotProduct,sum_sector (s := s)]
  · exact sum_congr rfl fun k _ => by rw [extend_apply];rfl
  intro k hk
  simp [extend,hk]

variable [Fintype E] (P : Network J E)

def block (s : R) : Matrix (Sector J s) (Sector J s) ℝ :=
  (dual P Q).submatrix Subtype.val Subtype.val

theorem block_symm (s : R) : (block P s)ᵀ = block P s := by
  ext i j
  exact dual_symm P j.val i.val

theorem block_nonneg (s : R) (i j : Sector J s) : 0 ≤ block P s i j :=
  dual_nonneg P _ _

theorem restrict_action (v : X → ℂ) (k : Sector J s) :
    ((dual P Q).map Complex.ofReal *ᵥ v) k.val =
      ((block P s).map Complex.ofReal *ᵥ (fun l : Sector J s => v l.val)) k := by
  rw [mulVec,dotProduct,sum_sector (s := s)]
  · rfl
  intro l hl
  simp [dual_zero P (show total k.val ≠ total l by rw [k.property]; exact Ne.symm hl)]

theorem extend_action (v : Sector J s → ℂ) :
    (dual P Q).map Complex.ofReal *ᵥ extend v =
      extend ((block P s).map Complex.ofReal *ᵥ v) := by
  funext k
  by_cases hk : total k = s
  · have he := restrict_action P (extend v) (⟨k,hk⟩ : Sector J s)
    rw [extend,dite_eq_left hk]
    simpa only [extend_apply] using he
  rw [extend,dite_eq_right hk,mulVec,dotProduct]
  refine sum_eq_zero fun l _ => ?_
  by_cases hl : total l = s
  · simp [dual_zero P (show total k ≠ total l by rw [hl];exact hk)]
  simp [extend,hl]

end Quench.FK.Network.Fourier
end
