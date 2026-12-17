import Kpz.ThermalCurrent.VertexLaurentTensor
import Kpz.ThermalRegister.CutConjugate

/-!
# Multiplication of register unitaries up to phase

A scalar phase in the braid has no effect on conjugation. Keeping
track of it until we pass to observables makes it possible to work
directly with the three local interchanges.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.Profile Kpz.ThermalRegister

namespace Laurent

variable {β γ δ : Type} [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {t k : ℕ}

open Kpz.Yangian.Mixed
open PowerSeries (coeff)

open ShortRoot

open Kpz.Lax Kpz.Profile.Cut Kpz.Rows.Finite

variable {m n : ℕ}

open Kpz.ThermalTransport.Auxiliary

variable {T : Ladder V h} {Q : RationalSquare V} {u : ℝ}
    {A B D : List (Slot T α)} {i j r : Slot T α}


def Phase (X Y : Mat α) := ∃ z : ℂ, ‖z‖ = 1 ∧ X = z • Y

namespace Phase

variable {X Y Z W : Mat α}

@[refl] lemma refl (X : Mat α) : Phase X X := ⟨1,norm_one,by rw [one_smul]⟩

lemma of_eq (e : X = Y) : Phase X Y := e ▸ refl _

lemma symm (h : Phase X Y) : Phase Y X := by
  obtain ⟨z,hz,rfl⟩ := h
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  exact ⟨z⁻¹,by rw [norm_inv,hz,inv_one],by rw [inv_smul_smul₀ hn]⟩

lemma trans (h : Phase X Y) (g : Phase Y Z) : Phase X Z := by
  obtain ⟨z,hz,rfl⟩ := h
  obtain ⟨w,hw,rfl⟩ := g
  exact ⟨z*w,by rw [norm_mul,hz,hw,one_mul],smul_smul ..⟩

instance : Trans (Phase (α:=α)) Phase Phase := ⟨trans⟩

lemma mul (h : Phase X Y) (g : Phase Z W) : Phase (X*Z) (Y*W) := by
  obtain ⟨z,hz,rfl⟩ := h
  obtain ⟨w,hw,rfl⟩ := g
  exact ⟨z*w,by rw [norm_mul,hz,hw,one_mul],by rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul]⟩

lemma left (h : Phase X Y) (U : Mat α) : Phase (U*X) (U*Y) := (refl _).mul h

lemma right (h : Phase X Y) (U : Mat α) : Phase (X*U) (Y*U) := h.mul (.refl _)

lemma map (h : Phase X Y) (f : Emb α β) : Phase (f X) (f Y) := by
  obtain ⟨z,hz,rfl⟩ := h
  exact ⟨z,hz,map_smul ..⟩

lemma adj (h : Phase X Y) : Phase Xᴴ Yᴴ := by
  obtain ⟨z,hz,rfl⟩ := h
  exact ⟨star z,by rw [norm_star,hz],conjTranspose_smul ..⟩

lemma turn (h : Phase X Y) (Z : Mat α) : turnBy X Z = turnBy Y Z := by
  obtain ⟨z,hz,rfl⟩ := h
  rw [turnBy,conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz,
    one_pow,Complex.ofReal_one,one_smul]
  rfl

end Phase

def IsUnitary (X : Mat α) := Xᴴ * X = 1

namespace IsUnitary

variable {X Y : Mat α}

lemma one : IsUnitary (1:Mat α) := by simp [IsUnitary]

lemma left (h : IsUnitary X) : Xᴴ * X = 1 := h

lemma right (h : IsUnitary X) : X * Xᴴ = 1 := mul_eq_one_comm.mp h

lemma adj (h : IsUnitary X) : IsUnitary Xᴴ := by rw [IsUnitary,conjTranspose_conjTranspose,h.right]

lemma mul (h : IsUnitary X) (g : IsUnitary Y) : IsUnitary (X*Y) := by
  rw [IsUnitary,conjTranspose_mul,← mul_assoc,mul_assoc _ Xᴴ X,h.left,mul_one,g.left]

lemma map (h : IsUnitary X) (f : Emb α β) : IsUnitary (f X) := by
  rw [IsUnitary,← star_adj,← map_mul,h.left,map_one]

lemma prod {κ : Type*} (l : List κ) (f : κ → Mat α)
    (h : ∀ i ∈ l, IsUnitary (f i)) : IsUnitary (l.map f).prod := by
  induction l with
  | nil => exact one
  | cons i l ih =>
    exact (h i (by simp)).mul (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

lemma commute_adjoint (h : IsUnitary X) (g : Commute X Y) : Commute Xᴴ Y := by
  change Xᴴ * Y = Y * Xᴴ
  calc
    _ = Xᴴ * (Y * X) * Xᴴ := by rw [mul_assoc,mul_assoc,h.right,mul_one]
    _ = _ := by rw [←g.eq,←mul_assoc,h.left,one_mul]

lemma commute_turn (h : IsUnitary X) (g : Commute X Y) : turnBy X Y = Y :=
  turnBy_move h.right g

end IsUnitary

end Laurent
end Kpz.ThermalCurrent
