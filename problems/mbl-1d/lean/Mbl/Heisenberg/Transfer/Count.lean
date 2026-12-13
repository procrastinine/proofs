module

public import Mbl.Heisenberg.Transfer.Variation
public import Mbl.Heisenberg.Locality.WallEmbedding
public import Mbl.Counting.Cut

/-!
# Measuring the number of up spins twice

The projections are onto whole count sectors. In a superposition of
configurations with equal count the first measurement preserves their
relative phases. We keep only the difference of the two readings.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Transfer

open Finset Matrix Mbl.Memory Mbl.TraceBasis Mbl.Counting
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

abbrev Reading (Λ : Finset ℤ) := Fin (Λ.card+1)

def up (Λ : Finset ℤ) (x : ℤ) (s : Config Λ) : Reading Λ :=
  ⟨∑ i : ↥Λ, if i.val ≤ x ∧ s i = true then 1 else 0, Nat.lt_succ_of_le (by
    have he : ∑ _i : ↥Λ, (1:ℕ) = Λ.card := by simp
    refine le_trans ?_ he.le
    exact sum_le_sum fun _ _ => by split <;> simp)⟩

variable {Λ Γ : Finset ℤ} {x : ℤ}

/-- Positive transfer increases the number of spins up on the left. -/
def change (i j : Reading Λ) : ℤ := (j.val:ℤ) - (i.val:ℤ)

def reading (i : Reading Λ) : ℝ := i.val

lemma reading_up (s : Config Λ) : reading (up Λ x s) = count Λ x s := by
  simp [reading,up,count]

lemma change_cast (i j : Reading Λ) : (change i j : ℝ) = reading j - reading i := by
  simp [change,reading]

def sector (Λ : Finset ℤ) (x : ℤ) := mask (up Λ x)

theorem projective (Λ : Finset ℤ) (x : ℤ) : Projective (sector Λ x) := by
  have he : partition (1 : Op Λ) (up Λ x) = sector Λ x := by
    funext i
    simp [partition,sector]
  rw [← he]
  exact partition_projective (one_mem _) _

theorem measured_charge (Λ : Finset ℤ) (x : ℤ) :
    charge (sector Λ x) reading = left Λ x := by
  ext s r
  rw [charge,Matrix.sum_apply]
  by_cases he : s = r
  · subst r
    simp [sector,mask,Matrix.smul_apply,Complex.real_smul,← reading_up,left,realDiag]
  · simp [sector,mask,Matrix.smul_apply,left,realDiag,he]

/-- The joint Born probabilities are summed over the requested differences. -/
def probability (x : ℤ) (σ U : Op Λ) (A : Set ℤ) : ℝ :=
  event (sector Λ x) σ U (fun i j => change i j ∈ A)

theorem normalized {σ U : Op Λ} (ht : trace σ = 1) (hu : U ∈ unitary (Op Λ)) :
    probability x σ U Set.univ = 1 := by
  simpa only [probability,event,Set.mem_univ,ite_true] using
    joint_normalized (projective Λ x) ht hu

/-- All finite restrictions of a state on the line. The compatibility
condition asks that expectations agree after tensoring with the identity. -/
structure LineState where
  density : ∀ Λ : Finset ℤ, Op Λ
  positive : ∀ Λ, (density Λ).PosSemidef
  normalized : ∀ Λ, trace (density Λ) = 1
  consistent : ∀ {Λ Γ : Finset ℤ} (h : Λ ⊆ Γ) (A : Op Λ),
    trace (embed h A * density Γ) = trace (A * density Λ)

end Mbl.Heisenberg.Transfer
