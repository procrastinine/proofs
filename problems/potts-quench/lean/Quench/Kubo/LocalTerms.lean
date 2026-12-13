module

public import Quench.Kubo.InteractionGrowth

/-!
# The interaction algebra of the periodic Potts chain
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Kubo.Locality

open Matrix NormedSpace
open scoped Classical Matrix.Norms.L2Operator
attribute [local instance 100] LieRing.ofAssociativeRing

variable {C : Type*} [Fintype C] [DecidableEq C] {n m l : ℕ}
  {i j k c : Fin n} {f : C → ℝ} {t r : ℝ}

local notation "Ω" n:arg => (Fin n → C)
local notation "Op" n:arg => (Matrix (Fin n → C) (Fin n → C) ℂ)


def flip (C : Type*) [Fintype C] [DecidableEq C] (i : Fin n) :=
  embed (Fin n → C) (recolour i)

def edge (C : Type*) [Fintype C] [DecidableEq C] (i j : Fin n) :=
  embed (Fin n → C) (Matrix.diagonal fun x => q C * δ (x i) (x j))

def hamiltonian (C : Type*) [Fintype C] [DecidableEq C] (n : ℕ) :=
  embed (Fin n → C) (H (finRotate n))

theorem hermitian (C : Type*) [Fintype C] [DecidableEq C] (n : ℕ) :
    (hamiltonian C n).IsHermitian := H_conjTranspose _ _

theorem moved_eq (D : Op n) (t : ℝ) : moved t D = evolve (hamiltonian C n) D t := by
  have h (t : ℝ) : turn (hamiltonian C n) t = unitary C n (-t) := by
    rw [turn,hamiltonian,embed_apply,unitary,RCLike.real_smul_eq_coe_smul (K := ℂ),
      smul_smul,Complex.ofReal_neg,neg_mul_neg,mul_comm]
    rfl
  rw [moved,evolve,h,h,neg_neg]

theorem recolour_update (i : Fin n) (x y : Ω n) :
    recolour i x y = ∑ a, δ (Function.update x i a) y := by
  by_cases h : ∀ j, j ≠ i → y j = x j
  · have he : recolour i x y = 1 :=
      prod_eq_one fun j hj => by rw [h j (mem_erase.mp hj).1,δ_self]
    have hr (a : C) : Function.update x i a = y ↔ a = y i := by
      refine ⟨fun ha => by simpa using congrFun ha i,fun ha => ?_⟩
      funext j
      by_cases hj : j = i
      · simp [hj,ha]
      simp [hj,h j hj]
    simp [he,δ,hr]
  push Not at h
  obtain ⟨j,hj,hy⟩ := h
  have he : recolour i x y = 0 := prod_eq_zero (mem_erase.mpr ⟨hj,mem_univ j⟩)
    (by simp [δ,hy])
  rw [he]
  symm
  refine sum_eq_zero fun a _ => ?_
  have hn : Function.update x i a ≠ y :=
    fun h => hy (by simpa [hj] using (congrFun h j).symm)
  simp [δ,hn]

theorem flip_apply (i : Fin n) (x : Ω n) (v : (Ω n) → ℂ) :
    (flip C i *ᵥ v) x = ∑ a, v (Function.update x i a) := by
  simp only [flip,embed_apply,Matrix.mulVec,dotProduct,Matrix.map_apply,
    recolour_update,Complex.ofReal_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp [δ,apply_ite Complex.ofReal,ite_mul]

theorem flip_hermitian (C : Type*) [Fintype C] [DecidableEq C] (i : Fin n) :
    (flip C i).IsHermitian := by
  rw [IsHermitian]
  ext x y
  simp only [flip,conjTranspose_apply,embed_apply,Matrix.map_apply,Complex.star_def,
    Complex.conj_ofReal,recolour]
  exact congrArg Complex.ofReal (prod_congr rfl fun _ _ => δ_symm _ _)

theorem flip_square (C : Type*) [Fintype C] [DecidableEq C] (i : Fin n) :
    flip C i * flip C i = q C • flip C i := by
  apply Matrix.mulVec_injective
  funext v x
  rw [← Matrix.mulVec_mulVec,Matrix.smul_mulVec,Pi.smul_apply]
  simp only [flip_apply, Function.update_idem,sum_const,card_univ,q]
  rw [← Nat.cast_smul_eq_nsmul ℝ]

theorem flip_norm (C : Type*) [Fintype C] [DecidableEq C] (i : Fin n) :
    ‖flip C i‖ ≤ q C := by
  have hp : 0 ≤ q C := Nat.cast_nonneg _
  have h := l2_opNorm_conjTranspose_mul_self (flip C i)
  rw [(flip_hermitian C i).eq,flip_square,norm_smul,Real.norm_of_nonneg hp] at h
  rcases (norm_nonneg (flip C i)).eq_or_lt with hz|hz
  · exact hz.ge.trans hp
  exact (mul_le_mul_iff_left₀ hz).mp h.ge

theorem flip_commute (C : Type*) [Fintype C] [DecidableEq C] (i j : Fin n) :
    Commute (flip C i) (flip C j) := by
  by_cases he : i = j
  · rw [he]
  apply Matrix.mulVec_injective
  funext v x
  simp only [← Matrix.mulVec_mulVec, flip_apply]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    congrArg v (Function.update_comm he _ _ _)

theorem factor_norm {d : (Ω n) → ℝ} (hr : 0 ≤ r) (h : ∀ x, |d x| ≤ r) :
    ‖embed (Ω n) (Matrix.diagonal d)‖ ≤ r := by
  have he : embed (Ω n) (Matrix.diagonal d) = Matrix.diagonal (fun i => (d i:ℂ)) := by
    ext i j
    by_cases h : i = j <;> simp [embed_apply,h]
  rw [he,l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hr).mpr fun i => by simpa using h i

theorem edge_norm (C : Type*) [Fintype C] [DecidableEq C] (i j : Fin n) :
    ‖edge C i j‖ ≤ q C := by
  have hp : 0 ≤ q C := Nat.cast_nonneg _
  refine factor_norm hp fun x => ?_
  by_cases h : x i = x j <;> simp [δ,h,hp,abs_of_nonneg hp]

theorem flip_diagonal {d : (Ω n) → ℝ} (h : ∀ x a, d (Function.update x i a) = d x) :
    Commute (flip C i) (embed (Ω n) (Matrix.diagonal d)) := by
  have he : embed (Ω n) (Matrix.diagonal d) = Matrix.diagonal (fun i => (d i:ℂ)) := by
    ext i j
    by_cases h : i = j <;> simp [embed_apply,h]
  rw [he]
  apply Matrix.mulVec_injective
  funext v x
  simp only [← Matrix.mulVec_mulVec,flip_apply,mulVec_diagonal,h,mul_sum]

theorem flip_edge (C : Type*) [Fintype C] [DecidableEq C] (h : i ≠ j) (h' : i ≠ k) :
    Commute (flip C i) (edge C j k) :=
  flip_diagonal fun _ _ => by simp [h.symm,h'.symm]

theorem flip_spin (h : i ≠ j) : Commute (flip C i) (embed (Ω n) (Twist.site j f)) :=
  flip_diagonal fun _ _ => by simp [h.symm]

theorem edge_diagonal (i j : Fin n) (d : (Ω n) → ℝ) :
    Commute (edge C i j) (embed (Ω n) (Matrix.diagonal d)) := by
  unfold edge
  have hh : Commute (Matrix.diagonal (fun x : Ω n => q C * δ (x i) (x j))) (Matrix.diagonal d) := by
    rw [Commute,SemiconjBy,diagonal_mul_diagonal,diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun _ => mul_comm _ _)
  exact hh.map (embed (Ω n))

end Quench.Potts.Kubo.Locality
end
