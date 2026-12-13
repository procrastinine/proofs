module

public import Mbl.Heisenberg.Transfer.Components
public import Mbl.Heisenberg.Locality.Wall

/-!
# Locality of net charge transfer

Removing the measured bond leaves a Hamiltonian commuting with the
count. Its evolution can be cancelled on the left of the propagator,
since it preserves every final count sector. The resulting unitary can
be approximated near the bond, independently of the initial state.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Transfer

open Finset Matrix Mbl.Memory Mbl.TraceBasis Mbl.Counting Locality
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {Λ Γ : Finset ℤ} {x : ℤ} {G : Op Λ}

lemma commutes_sector (hc : Commute G (left Λ x)) (i : Reading Λ) :
    Commute G (sector Λ x i) := by
  apply Matrix.ext
  intro s r
  rw [sector,mask,mul_diagonal,diagonal_mul]
  by_cases h : G s r = 0
  · simp [h]
  have hm := congrArg (fun B : Op Λ => B s r) hc.eq
  simp only [left,realDiag,mul_diagonal,diagonal_mul] at hm
  rw [mul_comm _ (G s r),mul_right_inj' h] at hm
  have he : up Λ x r = up Λ x s := by
    apply Fin.ext
    apply Nat.cast_injective (R := ℝ)
    change reading (up Λ x r) = reading (up Λ x s)
    rw [reading_up,reading_up]
    exact Complex.ofReal_injective hm
  rw [he,mul_comm]

lemma left_invariant (x : ℤ) (σ U : Op Λ) (A : Set ℤ)
    {V : Op Λ} (hu : V ∈ unitary (Op Λ)) (hc : Commute V (left Λ x)) :
    probability x σ (V * U) A = probability x σ U A := by
  have hh (i j : Reading Λ) :
      joint (sector Λ x) σ (V*U) i j = joint (sector Λ x) σ U i j := by
    have h : sector Λ x j * (V*U) * sector Λ x i =
        V * (sector Λ x j * U * sector Λ x i) := by
      rw [← mul_assoc,← (commutes_sector hc j).eq]
      simp only [mul_assoc]
    rw [joint,h,mass_trace,star_mul,← mul_assoc,mul_assoc _ (star V),
      (Unitary.mem_iff.mp hu).1,mul_one,← mass_trace]
    rfl
  simp only [probability,event,hh]

variable (W : ℝ) (ω : ℤ → ℝ) (x : ℤ)

/-- Cancelling the bond-deleted evolution on the other side would
in general change the prepared state. -/
theorem relative_probability (σ : Op Λ) (t : ℝ) (A : Set ℤ) :
    probability x σ (star (wallUnitary Λ W ω x (-t))) A =
      probability x σ (propagator (H Λ W ω) (-t)) A := by
  let G := H Λ W ω - exchange Λ x
  have gh : IsSelfAdjoint G := (H_selfAdjoint _ _ _).sub (exchange_selfAdjoint _ _)
  have gc : Commute G (left Λ x) := by
    unfold G
    apply sub_eq_zero.mp
    rw [sub_mul,mul_sub,sub_sub_sub_comm,commutator_left,sub_self]
  have hc : Commute (propagator G t) (left Λ x) :=
    ((gc.smul_left Complex.I).smul_left t).exp_left
  rw [wallUnitary,relative,star_mul,star_star,propagator_neg gh,star_star]
  exact left_invariant x σ _ _ (propagator_unitary gh t) hc

/-- Probability of an event in the signed change of the up-spin count. -/
def finite (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (x : ℤ) (σ : Op Λ)
    (t : ℝ) (A : Set ℤ) : ℝ :=
  probability x σ (propagator (H Λ W ω) (-t)) A

theorem approximate (ρ : LineState) (A : Set ℤ) :
    LocalApprox (fun Γ t => finite Γ W ω x (ρ.density Γ) t A) (window x (x+1)) 2 := by
  intro n Γ h t
  let Δ := window x (x+1) n
  let V := wallUnitary Δ W ω x (-t)
  have hU := wallUnitary_mem Γ W ω x (-t)
  have hV := wallUnitary_mem Δ W ω x (-t)
  have hu : embed h (star V) ∈ unitary (Op Γ) := by
    have hv := Unitary.mem_iff.mp (Unitary.star_mem hV)
    rw [Unitary.mem_iff,← map_star,← map_mul,← map_mul,hv.1,hv.2,map_one]
    exact ⟨rfl,rfl⟩
  dsimp only [finite]
  rw [← relative_probability,← relative_probability,← probability_embed ρ h]
  refine (event_dist (projective Γ x) (ρ.positive Γ) (ρ.normalized Γ)
    (Unitary.star_mem hU) hu (fun i j => change i j ∈ A)).trans ?_
  rw [map_star, ← star_sub, norm_star]
  exact (wallUnitary_truncate W ω x n h (-t)).trans_eq (by rw [abs_neg]; ring)

end Mbl.Heisenberg.Transfer
