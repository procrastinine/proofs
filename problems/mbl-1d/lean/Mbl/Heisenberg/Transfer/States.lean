module

public import Mbl.Heisenberg.Transfer.Count
public import Mbl.Heisenberg.Theorem

/-!
# Product preparations and the trace state

Measuring the initial count leaves a product of fixed spins unchanged.
For a domain wall, the second reading minus the first is the negative
of the number of overturned spins. Thus a single final measurement in
that experiment has the same law as the signed transfer after reversing
the sign.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Transfer

open Finset Matrix Mbl.Memory Mbl.LateTime Mbl.TraceBasis
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {Λ Γ : Finset ℤ}

/-- The rank-one density matrix of a spin configuration. -/
def basisDensity (s : Config Λ) : Op Λ :=
  realDiag fun r => if r = s then 1 else 0

lemma trace_basisDensity (s : Config Λ) (A : Op Λ) :
    trace (A * basisDensity s) = A s s := by
  rw [trace,sum_eq_single_of_mem s (mem_univ _)]
  · simp [basisDensity,realDiag]
  · intro i _ hi
    simp [basisDensity,realDiag,hi]

/-- Restrict a fixed configuration on the line to each finite set. -/
def productState (s : ℤ → Bool) : LineState where
  density Λ := basisDensity (fun i : ↥Λ => s i.val)
  positive Λ := by
    apply Matrix.PosSemidef.diagonal
    intro r
    simp only [Pi.zero_apply]
    split <;> simp
  normalized Λ := by
    simpa only [one_mul,Matrix.one_apply_eq] using
      trace_basisDensity (fun i : ↥Λ => s i.val) (1 : Op Λ)
  consistent h A := by
    rw [trace_basisDensity,trace_basisDensity,embed_apply,ite_eq_left (fun _ _ => rfl)]
    rfl

lemma tracial_expectation (A : Op Λ) :
    trace (A * Mbl.Counting.tracial (Config Λ)) = trace A / (Fintype.card (Config Λ) : ℂ) := by
  rw [Mbl.Counting.tracial,mul_smul_comm,mul_one,trace_smul,Complex.real_smul,
    Complex.ofReal_inv,Complex.ofReal_natCast,div_eq_mul_inv,mul_comm]

lemma tracial_consistent (h : Λ ⊆ Γ) (A : Op Λ) :
    trace (embed h A * Mbl.Counting.tracial (Config Γ)) =
      trace (A * Mbl.Counting.tracial (Config Λ)) := by
  rw [tracial_expectation,tracial_expectation]
  apply Complex.ext
  · rw [Complex.div_natCast_re,Complex.div_natCast_re]
    exact normalizedTrace_embed h A
  · rw [Complex.div_natCast_im,Complex.div_natCast_im]
    have he := normalizedTrace_embed h (Complex.I • A)
    simpa only [map_smul,normalizedTrace,trace_smul,smul_eq_mul,Complex.mul_re,
      Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,neg_div,neg_inj] using he

/-- The infinite-temperature state is compatible with every inclusion
of finite sets. -/
def tracial : LineState where
  density Λ := Mbl.Counting.tracial (Config Λ)
  positive _ := Mbl.Counting.tracial_pos
  normalized _ := Mbl.Counting.trace_tracial
  consistent := tracial_consistent

private lemma joint_basis (x : ℤ) (s : Config Λ) (U : Op Λ) (i j : Reading Λ) :
    Mbl.Counting.joint (sector Λ x) (basisDensity s) U i j =
      if up Λ x s = i then
        ∑ r, if up Λ x r = j then Complex.normSq (U r s) else 0
      else 0 := by
  rw [Mbl.Counting.joint,Mbl.Counting.mass_trace,trace_basisDensity,Mbl.Localization.column_mass]
  by_cases hi : up Λ x s = i
  · rw [ite_eq_left hi]
    refine sum_congr rfl fun r _ => ?_
    by_cases hj : up Λ x r = j <;> simp [sector,mask,Matrix.mul_diagonal,Matrix.diagonal_mul,hi,hj]
  · simp [sector,mask,Matrix.mul_diagonal,hi]

/-- For a configuration with a known initial reading, the joint law
reduces to a sum of column probabilities of the evolution. -/
theorem probability_basis (x : ℤ) (s : Config Λ) (U : Op Λ) (A : Set ℤ) :
    probability x (basisDensity s) U A =
      ∑ r, if change (up Λ x s) (up Λ x r) ∈ A then Complex.normSq (U r s) else 0 := by
  rw [probability,event,sum_eq_single_of_mem (up Λ x s) (mem_univ _)]
  · simp only [joint_basis,ite_true,ite_sum_zero]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    rw [sum_eq_single_of_mem (up Λ x r) (mem_univ _)]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
  · intro i _ hi
    simp [joint_basis,Ne.symm hi]

def wallState (x : ℤ) : LineState := productState (fun i => decide (i ≤ x))

lemma wall_density (Λ : Finset ℤ) (x : ℤ) :
    (wallState x).density Λ = Locality.initial Λ x := rfl

lemma wall_change (x : ℤ) (s : Config Λ) :
    change (up Λ x (wall Λ x)) (up Λ x s) = -(overturned Λ x s : ℤ) := by
  apply Int.cast_injective (α := ℝ)
  rw [change_cast,reading_up,reading_up,Int.cast_neg,Int.cast_natCast,← overturned_eq,neg_sub]

/-- The two-time law agrees on every event with the one-time measurement
of overturned spins in the domain-wall experiment. -/
theorem wall_probability (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (x : ℤ) (t : ℝ) (A : Set ℕ) :
    probability x ((wallState x).density Λ) (propagator (H Λ W ω) (-t))
      {k : ℤ | k ≤ 0 ∧ (-k).toNat ∈ A} = Experiment.probability Λ W ω x t A := by
  rw [wall_density,show Locality.initial Λ x = basisDensity (wall Λ x) from rfl,
    probability_basis,Experiment.probability_eq,wallLaw_born]
  refine sum_congr rfl fun s _ => ?_
  simp [wall_change]

end Mbl.Heisenberg.Transfer
