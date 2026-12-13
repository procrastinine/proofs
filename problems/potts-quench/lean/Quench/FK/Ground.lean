module

public import Quench.FK.NetworkOrder

/-!
# Ground states for arbitrary finite Potts networks

Strict positivity of all transverse couplings allows every row
configuration to reach every other in positive imaginary time.
The strictly positive heat kernel gives a common positive eigenvector
of the Hamiltonian. A quadratic-form estimate shows that it minimizes
the energy. No lower bound uniform in the volume is required.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK.Network

open Matrix Potts NormedSpace
variable {J E C : Type*} [Fintype J] [DecidableEq J] [Fintype E] [Fintype C] [DecidableEq C]
  (A : Network J E)

theorem raw_symm : (A.raw C)ᵀ = A.raw C := by
  ext x y
  rw [Matrix.transpose_apply, raw_apply, raw_apply]
  have hr (i : J) : recolour i y x = recolour i x y :=
    prod_congr rfl fun _ _ => δ_symm _ _
  simp only [hr]
  by_cases h : y = x
  · rw [h]
  · simp [δ, h, Ne.symm h]

theorem neighbour {j : J} (hj : 0 < A.field j) (x y : J → C)
    (h : ∀ k, k ≠ j → x k = y k) : 0 < A.raw C x y := by
  rw [raw_apply]
  have he : recolour j x y = 1 := prod_eq_one fun k hk => by
    rw [h k (mem_erase.mp hk).1, δ_self]
  refine add_pos_of_pos_of_nonneg ?_ (mul_nonneg (δ_nonneg _ _)
    (sum_nonneg fun e _ => mul_nonneg (A.exchange_nonneg e)
      (mul_nonneg (Nat.cast_nonneg _) (δ_nonneg _ _))))
  exact sum_pos' (fun i _ => mul_nonneg (A.field_nonneg i)
    (prod_nonneg fun _ _ => δ_nonneg _ _)) ⟨j,mem_univ j,by rw [he,mul_one]; exact hj⟩

variable [Nonempty C]

theorem heat_symm (E₀ t : ℝ) : (A.heat C E₀ t)ᵀ = A.heat C E₀ t := by
  rw [heat_eq, transpose_smul, ← Matrix.exp_transpose, transpose_smul, raw_symm]

theorem heat_neighbour {j : J} (hj : 0 < A.field j) (E₀ : ℝ) {t : ℝ} (ht : 0 < t)
    (x y : J → C) (h : ∀ k, k ≠ j → x k = y k) : 0 < A.heat C E₀ t x y := by
  rw [heat_eq, Matrix.smul_apply, smul_eq_mul]
  apply mul_pos (Real.exp_pos _)
  apply lt_of_lt_of_le _ (Heat.exp_lower A.raw_nonneg ht.le x y)
  rw [Matrix.add_apply, Matrix.one_apply]
  exact add_pos_of_nonneg_of_pos (by split <;> simp) (mul_pos ht (A.neighbour hj x y h))

theorem heat_positive (ha : ∀ j, 0 < A.field j) (E₀ : ℝ) {t : ℝ} (ht : 0 < t)
    (x y : J → C) : 0 < A.heat C E₀ t x y := by
  suffices h : ∀ S : Finset J, (∀ i ∉ S, x i = y i) → 0 < A.heat C E₀ t x y from
    h univ (by simp)
  intro S
  induction S using Finset.induction_on generalizing t x with
  | empty =>
    intro h
    have he : x = y := funext fun i => h i (notMem_empty _)
    rw [he]
    exact A.heat_diagonal _ ht.le _
  | @insert j S _ ih =>
    intro h
    let z := Function.update x j (y j)
    have hz (i : J) (hi : i ≠ j) : x i = z i := by simp [z,hi]
    have hz' (i : J) (hi : i ∉ S) : z i = y i := by
      by_cases he : i = j
      · simp [z,he]
      exact (hz i he).symm.trans (h i (by simp [hi,he]))
    have ht' := half_pos ht
    rw [← add_halves t, heat_add, Matrix.mul_apply]
    exact sum_pos' (fun i _ => mul_nonneg (A.heat_nonneg _ ht'.le _ _)
      (A.heat_nonneg _ ht'.le _ _)) ⟨z,mem_univ _,mul_pos
        (A.heat_neighbour (ha j) E₀ ht' x z hz) (ih ht' z hz')⟩

structure Ground (A : Network J E) (C : Type*) [Fintype C] [DecidableEq C] where
  x : (J → C) → ℝ
  energy : ℝ
  pos : ∀ i, 0 < x i
  eigen : A.H C *ᵥ x = energy • x

theorem ground_exists (ha : ∀ j, 0 < A.field j) : Nonempty (Ground A C) := by
  have hp := A.heat_positive (C := C) ha 0 one_pos
  obtain ⟨x,b,hx,_,he⟩ := Perron.exists_positive hp
  have hc : Commute (A.heat C 0 1) (A.H C) := by
    rw [heat, zero_smul, zero_sub, one_smul]
    exact (Commute.refl (A.H C)).neg_left.exp_left
  obtain ⟨e,h⟩ := Perron.commute hp hx he hc
  exact ⟨⟨x,e,hx,h⟩⟩

namespace Ground

variable {A} (Ω : Ground A C)

def ofVacuum {s : Equiv.Perm J} (v : Vacuum s C) : Ground (uniform s) C where
  x := v.x
  energy := v.energy
  pos := v.pos
  eigen := by rw [uniform_H, v.stationary]

omit [Nonempty C] in
theorem raw_eigen : A.raw C *ᵥ Ω.x = (A.shift - Ω.energy) • Ω.x := by
  rw [raw_eq, sub_mulVec, smul_mulVec, one_mulVec, Ω.eigen, sub_smul]

theorem stationary (t : ℝ) : A.heat C Ω.energy t *ᵥ Ω.x = Ω.x := by
  have he : (Ω.energy • (1 : Matrix (J → C) (J → C) ℝ) - A.H C) *ᵥ Ω.x =
      (0 : ℝ) • Ω.x := by rw [sub_mulVec, smul_mulVec, one_mulVec, Ω.eigen, sub_self, zero_smul]
  rw [heat, Heat.exp_eigen he t, mul_zero, Real.exp_zero, one_smul]

omit [Nonempty C] in
theorem minimum (y : (J → C) → ℝ) : Ω.energy * (y ⬝ᵥ y) ≤ y ⬝ᵥ (A.H C *ᵥ y) := by
  have hl : (A.raw C)ᵀ *ᵥ Ω.x = (A.shift - Ω.energy) • Ω.x := by rw [raw_symm, Ω.raw_eigen]
  have h := Perron.form_bound A.raw_nonneg Ω.pos Ω.raw_eigen hl y
  rw [raw_eq, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul] at h
  linarith

end Ground

end Quench.FK.Network
