import Kpz.Graded.Gate

/-!
# Local conservation of the energy current

For two consecutive graded swaps A and B, the commutator of A + B with
[A,B] is a difference of translates. The signs in the braid relation
agree because each pair of colours crosses exactly once on either side.
-/

noncomputable section

open Matrix Kpz.LaxFamily

namespace Kpz.Graded

variable {d : ℕ} (odd : Fin d → Prop) [DecidablePred odd]

private abbrev Triple (d : ℕ) := Fin d × Fin d × Fin d

private lemma left_action (M : Matrix (Triple d) (Triple d) ℂ) (a b c : Fin d) (j : Triple d) :
    (emb12 (κ' := Fin d) (swapM odd) * M) (a,b,c) j = sg odd a b * M (b,a,c) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (b,a,c)]
  · simp [emb12, swapM]
  · rintro ⟨x,y,z⟩ _ h
    simp only [emb12_apply, swapM, of_apply]
    split_ifs with e f
    · exact (h (Prod.ext e.2.symm (Prod.ext e.1.symm f.symm))).elim
    all_goals simp
  · simp

private lemma right_action (M : Matrix (Triple d) (Triple d) ℂ) (a b c : Fin d) (j : Triple d) :
    (emb23 (ι := Fin d) (swapM odd) * M) (a,b,c) j = sg odd b c * M (a,c,b) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (a,c,b)]
  · simp [emb23, swapM]
  · rintro ⟨x,y,z⟩ _ h
    simp only [emb23_apply, swapM, of_apply]
    split_ifs with e f
    · exact (h (Prod.ext e.symm (Prod.ext f.2.symm f.1.symm))).elim
    all_goals simp
  · simp

theorem graded_braid :
    let A := emb12 (κ' := Fin d) (swapM odd)
    let B := emb23 (ι := Fin d) (swapM odd)
    A * B * A = B * A * B := by
  suffices h : ∀ M : Matrix (Triple d) (Triple d) ℂ,
      emb12 (κ' := Fin d) (swapM odd) * (emb23 (ι := Fin d) (swapM odd) * (emb12 (κ' := Fin d) (swapM odd) * M)) =
      emb23 (ι := Fin d) (swapM odd) * (emb12 (κ' := Fin d) (swapM odd) * (emb23 (ι := Fin d) (swapM odd) * M)) by
    simpa only [mul_one, mul_assoc] using h 1
  intro M
  ext ⟨a,b,c⟩ j
  simp only [left_action, right_action]
  ring

/-- The central terms in the time derivative telescope on summing over the chain. -/
theorem energy_commutator :
    let A := emb12 (κ' := Fin d) (swapM odd)
    let B := emb23 (ι := Fin d) (swapM odd)
    (A+B) * (A*B-B*A) - (A*B-B*A) * (A+B) = 2 * (B-A) := by
  have hs : swapM odd * swapM odd = 1 := by
    ext ⟨a,b⟩ ⟨x,y⟩
    have h := swapM_sum odd a b (fun z => swapM odd z (x,y))
    simp only [smul_eq_mul] at h
    rw [Matrix.mul_apply, h, Matrix.one_apply]
    simp only [Prod.mk.injEq, swapM, of_apply, sg_comm odd b a, mul_ite, sg_sq, mul_zero, and_comm]
  let A := emb12 (κ' := Fin d) (swapM odd)
  let B := emb23 (ι := Fin d) (swapM odd)
  have hA : A * A = 1 := by unfold A; rw [← emb12_mul, hs, emb12_one]
  have hB : B * B = 1 := by unfold B; rw [← emb23_mul, hs, emb23_one]
  have hbr : A * B * A = B * A * B := graded_braid odd
  change (A+B) * (A*B-B*A) - (A*B-B*A) * (A+B) = 2 * (B-A)
  calc
    _ = A*A*B + B*(A*A) - B*B*A - A*(B*B) + 2*(B*A*B-A*B*A) := by noncomm_ring
    _ = _ := by rw [hA, hB, hbr]; noncomm_ring

end Kpz.Graded
