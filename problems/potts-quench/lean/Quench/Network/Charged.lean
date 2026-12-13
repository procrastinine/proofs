module

public import Quench.Network.FormFactor

/-!
# Every nonzero charge reaches the global first excitation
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

variable [Fintype E] {P : Network J E} {s : ZMod Q}

variable {e : ℝ} {v : (J → ZMod Q) → ℂ}


variable (Ω : Ground P (ZMod Q)) {σ : ZMod Q → ℝ}

variable [Nonempty J]

omit [Nonempty J] in
theorem vector_ne (L : Ω.First σ) : L.vector ≠ 0 := fun h => by
  have hp := L.positive
  rw [h,dotProduct_zero] at hp
  exact lt_irrefl _ hp

theorem Lowest.level (F : Lowest P s) (hc : P.Connected) (hp : ∀ j, 0 < P.field j)
    (hq : 2 ≤ q R) (hs : s ≠ 0) (L : Ω.First σ) : F.energy = L.level := by
  refine le_antisymm ?_ (F.above Ω hp hs L)
  obtain ⟨O⟩ := lowest_exists hc (0:R)
  obtain ⟨K⟩ := Ω.first_exists hp hq (spin_center hs) (spin_ne s)
  have he : Eigen P K.level (fun a => (K.vector a:ℂ)) := complexify K.eigen
  exact (F.minimum (form_nonzero Ω hp O K.positive)
    (he.block_action s)).trans (K.minimal (vector_ne Ω L) L.eigen L.excited)

def opposite (k : Sector J (-s)) : Sector J s :=
  ⟨-k.val,by rw [total_neg,k.property,neg_neg]⟩

omit [Nonempty J] in
theorem Lowest.coeff (F : Lowest P s) (k : Sector J (-s)) :
    Fourier.coeff F.physical (-s) k = Fintype.card (X) * F.vec (opposite k) := by
  have hi := inversion (extend F.vec) (opposite k).val
  rw [extend_apply,show -(opposite k).val = k.val from neg_neg _] at hi
  exact hi

theorem Lowest.positive (O : Lowest P (0:R)) (F : Lowest P s) (j : J) :
    0 < (form O.physical F.physical (-s) j).re := by
  let : Nonempty (Sector J (0:R)) := inhabited _
  rw [form_eq,Complex.re_sum]
  refine sum_pos (fun k _ => ?_) univ_nonempty
  rw [F.coeff]
  simp only [vec,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.natCast_re,Complex.natCast_im,mul_zero,zero_mul,sub_zero]
  exact mul_pos (O.pos _) (mul_pos (by positivity) (F.pos _))

/-- In particular a probe on a single site always sees the first
charged vector. The two factors in the matrix element carry
opposite charges. -/
theorem Lowest.visible (F : Lowest P s) (hc : P.Connected)
    (hp : ∀ j, 0 < P.field j) (j : J) : form (vac Ω) F.physical (-s) j ≠ 0 := by
  obtain ⟨O⟩ := lowest_exists hc (0:R)
  obtain ⟨c,_,he⟩ := O.proportional Ω hp
  intro hz
  have h := O.positive F j
  rw [he,form_smul,hz,mul_zero,Complex.zero_re] at h
  exact lt_irrefl _ h

end Quench.FK.Network.Fourier
end
