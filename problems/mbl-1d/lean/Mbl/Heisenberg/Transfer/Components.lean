module

public import Mbl.Heisenberg.Transfer.Count

/-!
# Resolving the propagator by charge change

For a fixed difference k, matrix elements with different initial
counts also have different final counts. Thus the probability of k is
the mass of one matrix, even for an initial state with coherences.
The matrix is unchanged by adding spectator spins.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Transfer

open Finset Matrix Mbl.Memory Mbl.TraceBasis Mbl.Counting
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {Λ Γ : Finset ℤ}

def component (x : ℤ) (U : Op Λ) (k : ℤ) : Op Λ :=
  Matrix.of fun s r => if change (up Λ x r) (up Λ x s) = k then U s r else 0

lemma component_embed (h : Λ ⊆ Γ) (U : Op Λ) (x k : ℤ) :
    component x (embed h U) k = embed h (component x U k) := by
  ext s r
  simp only [component,Matrix.of_apply,embed_apply]
  by_cases hs : ∀ j : ↥Γ, j.val ∉ Λ → s j = r j
  · have he : change (up Γ x r) (up Γ x s) =
        change (up Λ x (restrictConfig h r)) (up Λ x (restrictConfig h s)) := by
      apply Int.cast_injective (α := ℝ)
      simp only [change_cast,reading_up]
      exact Locality.count_difference h x r s (fun j hj => (hs j hj).symm)
    simp only [ite_eq_left hs,he]
  · simp only [ite_eq_right hs,ite_self]

private lemma component_block (U : Op Λ) (x k : ℤ) (i j : Reading Λ) :
    sector Λ x j * component x U k * sector Λ x i =
      if change i j = k then sector Λ x j * U * sector Λ x i else 0 := by
  ext s r
  rw [apply_ite (fun A : Op Λ => A s r)]
  by_cases hi : up Λ x r = i
  · subst i
    by_cases hj : up Λ x s = j
    · subst j
      simp [sector,mask,mul_diagonal,diagonal_mul,component]
    · simp [sector,mask,mul_diagonal,diagonal_mul,hj]
  · simp [sector,mask,mul_diagonal,diagonal_mul,hi]

private lemma charge_preserving (U : Op Λ) (x k : ℤ) (i : Reading Λ) :
    Commute (sector Λ x i) (star (component x U k) * component x U k) := by
  apply Matrix.ext
  intro s r
  rw [sector,mask,diagonal_mul,mul_diagonal]
  by_cases he : up Λ x s = up Λ x r
  · rw [he,mul_comm]
  have hz : (star (component x U k) * component x U k) s r = 0 := by
    rw [Matrix.mul_apply]
    refine sum_eq_zero fun a _ => ?_
    rw [Matrix.star_apply]
    by_cases hs : change (up Λ x s) (up Λ x a) = k
    · have hr : change (up Λ x r) (up Λ x a) ≠ k := by
        intro hr
        apply he
        apply Fin.ext
        unfold change at hs hr
        omega
      simp [component,hr]
    · simp [component,hs]
  rw [hz,mul_zero,zero_mul]

theorem atom (x : ℤ) (σ U : Op Λ) (k : ℤ) :
    probability x σ U {k} = mass σ (component x U k) := by
  let P := sector Λ x
  let V := component x U k
  have hp : Projective P := projective Λ x
  have hj (i j : Reading Λ) :
      (if change i j ∈ ({k} : Set ℤ) then joint P σ U i j else 0) =
        joint P σ V i j := by
    unfold P V
    rw [joint,joint,component_block]
    by_cases h : change i j = k <;> simp [h,mass]
  have hi (i : Reading Λ) : star (V * P i) * (V * P i) = P i * (star V * V) := by
    have hh : Commute (P i) (star V * V) := charge_preserving U x k i
    rw [star_mul, ← mul_assoc, mul_assoc (star (P i)), mul_assoc, ← hh.eq,
      ← mul_assoc, self_projection hp]
  have he : probability x σ U {k} = ∑ i, ∑ j, joint P σ V i j := by
    unfold probability event
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [← hj]
    by_cases h : change i j ∈ ({k} : Set ℤ) <;> simp only [h,↓reduceIte]
    rfl
  rw [he,sum_joint hp]
  simp_rw [mass_trace,hi]
  rw [← Complex.re_sum, ← trace_sum, ← Matrix.sum_mul, ← Matrix.sum_mul,
    sum_projections hp,one_mul]

theorem atom_embed (ρ : LineState) (h : Λ ⊆ Γ) (x k : ℤ) (U : Op Λ) :
    probability x (ρ.density Γ) (embed h U) {k} = probability x (ρ.density Λ) U {k} := by
  rw [atom,atom,component_embed,mass_trace,mass_trace,← map_star,← map_mul,ρ.consistent]

/-- It suffices to sum over any finite set containing all possible readings
of the difference in this volume. -/
lemma sum_atoms (x : ℤ) (σ U : Op Λ) (A : Set ℤ) {N : ℕ} (hn : Λ.card ≤ N) :
    probability x σ U A =
      ∑ k ∈ Finset.Icc (-(N:ℤ)) (N:ℤ), if k ∈ A then probability x σ U {k} else 0 := by
  let d := Finset.Icc (-(N:ℤ)) (N:ℤ)
  have he (i j : Reading Λ) : change i j ∈ d := by
    have := i.isLt
    have := j.isLt
    rw [Finset.mem_Icc]
    unfold change
    omega
  simp only [probability,event]
  rw [← sum_filter]
  conv_rhs =>
    rw [sum_comm]
    arg 2
    ext i
    rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : change i j ∈ A
  · rw [sum_eq_single_of_mem (change i j) (mem_filter.mpr ⟨he i j,h⟩)]
    · simp only [h, Set.mem_singleton_iff,↓reduceIte]
    · intro k _ hk
      exact ite_eq_right (fun h => hk (Set.mem_singleton_iff.mp h).symm)
  · rw [ite_eq_right h]
    symm
    refine sum_eq_zero fun k hk => ?_
    apply ite_eq_right
    intro e
    have e' : change i j = k := e
    exact h (e'.symm ▸ (mem_filter.mp hk).2)

theorem probability_embed (ρ : LineState) (h : Λ ⊆ Γ) (U : Op Λ) (x : ℤ) (A : Set ℤ) :
    probability x (ρ.density Γ) (embed h U) A = probability x (ρ.density Λ) U A := by
  rw [sum_atoms _ _ _ _ (le_refl Γ.card),sum_atoms _ _ _ _ (card_le_card h)]
  simp only [atom_embed]

end Mbl.Heisenberg.Transfer
