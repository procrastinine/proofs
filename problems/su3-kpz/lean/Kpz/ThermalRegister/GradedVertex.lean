import Kpz.ThermalRegister.LeadingBraid
import Kpz.ThermalRegister.EndSpectrum

/-!
# A graded reversal law for physical matrix elements

The polynomial braid on three sites constrains the order of vanishing
of each block, hence the grades. Vectorization translates the equal
order identity to a weighted adjoint relation for matrix elements
of the channel.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Kronecker

namespace Kpz.ThermalRegister

variable {N : ℕ} {G : LieAlg N}
  {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  (A : Rep G α) (B : Rep G β)

variable {A B} {Sec : LaxData.Sectors A.T}
  {g : Fin (Sec.k+1) → ℕ} {D : Fin (Sec.k+1) → ℝ}
  {U : PairM α β}

/-- A site coefficient cannot raise the grade of the register. -/
def Down (Sec : LaxData.Sectors A.T) (g : Fin (Sec.k+1) → ℕ) (U : PairM α β) : Prop :=
  ∀ i j, g i < g j → ∀ (X : Mat α) (a b : β), Sec.P j (blkM (vcj U (Sec.P i X)) a b) = 0

/-- Together with its reversal the channel is triangular on grades.
Within a grade the two orientations are weighted adjoints. -/
structure Graded (Sec : LaxData.Sectors A.T) (g : Fin (Sec.k+1) → ℕ)
    (D : Fin (Sec.k+1) → ℝ) (U : PairM α β) : Prop where
  forward : Down (A:=A) Sec g U
  backward : Down (A:=A) Sec g Uᴴ
  pair : ∀ i j, g i = g j → ∀ (X Y : Mat α) (a b : β),
    (D j:ℂ) * pairing (blkM (vcj U (Sec.P i X)) a b) (Sec.P j Y) =
      (D i:ℂ) * pairing (Sec.P i X) (blkM (vcj Uᴴ (Sec.P j Y)) b a)

theorem Graded.inverse (h : Graded (A:=A) Sec g D U) :
    Graded (A:=A) Sec g D Uᴴ := by
  refine ⟨h.backward, by rw [conjTranspose_conjTranspose]; exact h.forward, ?_⟩
  intro i j hij X Y a b
  have he := congrArg star (h.pair j i hij.symm Y X b a).symm
  simp only [star_mul', pairing_swap] at he
  rw [Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal] at he
  rw [conjTranspose_conjTranspose]
  exact he

theorem dual_entry {F T : Mat α} {v w : ℝ} (h : (v:ℂ) • F = (w:ℂ) • Tᴴ)
    (x y : α → ℂ) :
    (v:ℂ) * (star (F *ᵥ x) ⬝ᵥ y) = (w:ℂ) * (star x ⬝ᵥ (T *ᵥ y)) := by
  have he := congrArg (fun M : Mat α => star (M *ᵥ x) ⬝ᵥ y) h
  simp only [smul_mulVec, star_smul, smul_dotProduct, smul_eq_mul, star_mulVec,
    conjTranspose_conjTranspose, ← dotProduct_mulVec, Complex.star_def, Complex.conj_ofReal] at he
  rw [star_mulVec, ← dotProduct_mulVec]
  exact he

def vertexMatrix (U : PairM α β) (a b : β) :=
  physical a b (emb13 Uᴴ * emb23 (pt U))

theorem vertexMatrix_apply (a b : β) (X : Mat α) :
    vertexMatrix U a b *ᵥ flatten X = flatten (blkM (vcj U X) a b) := by
  rw [vertexMatrix, physical_entry, vcj_apply]

variable [Nonempty α] [Nonempty β]
  {e : Fin (Sec.k+1) → ℝ} {hc : ∀ i X, A.cas (Sec.P i X) = (e i:ℂ) • Sec.P i X}
  {d : ℕ} {R : ℝ → PairM α β} (r : LiftGate R)
  (L : Leading (endSpectrum Sec e hc) d)
  (hr : ∀ u, GateAt A B u (R u))

theorem flattened_block (i j : Fin (Sec.k+1)) (a b : β) (X : Mat α) :
    (asPair (Sec.P j) * vertexMatrix U a b * asPair (Sec.P i)) *ᵥ flatten X =
      flatten (Sec.P j (blkM (vcj U (Sec.P i X)) a b)) := by
  simp only [← mulVec_mulVec, asPair_apply, vertexMatrix_apply]

include r hr

theorem Leading.down {u : ℝ} (hu : R (-u) = (R u)ᴴ) : Down (A:=A) Sec L.grade (R u) := by
  intro i j hij X a b
  have he := (L.crossing_blocks r hr u a b i j).1 hij
  rw [hu] at he
  apply flatten_injective
  rw [← flattened_block, map_zero]
  exact (congrArg (fun M : PairM α α => M *ᵥ flatten X) he).trans (zero_mulVec _)

theorem Leading.graded {u : ℝ} (hu : R (-u) = (R u)ᴴ) :
    Graded (A:=A) Sec L.grade L.D (R u) := by
  have hv : R (- -u) = (R (-u))ᴴ := by rw [neg_neg, hu, conjTranspose_conjTranspose]
  refine ⟨L.down r hr hu, hu ▸ L.down r hr hv, ?_⟩
  intro i j hij X Y a b
  let P := endSpectrum Sec e hc
  have he := (L.crossing_blocks r hr u a b i j).2 hij
  have ht : P.P j * physical a b (emb23 (pt (R u)) * emb13 (R (-u))) * P.P i =
      (P.P i * vertexMatrix (R u)ᴴ b a * P.P j)ᴴ := by
    rw [physical_adjoint, hu, vertexMatrix, conjTranspose_mul, conjTranspose_mul,
      P.herm, P.herm, mul_assoc]
  rw [ht, hu] at he
  have hx := dual_entry he (flatten X) (flatten Y)
  change (L.D j:ℂ) * (star ((asPair (Sec.P j) * vertexMatrix (R u) a b *
      asPair (Sec.P i)) *ᵥ flatten X) ⬝ᵥ flatten Y) =
      (L.D i:ℂ) * (star (flatten X) ⬝ᵥ ((asPair (Sec.P i) * vertexMatrix (R u)ᴴ b a *
      asPair (Sec.P j)) *ᵥ flatten Y)) at hx
  have hproj (l : Fin (Sec.k + 1)) (M T : Mat α) :
      pairing (Sec.P l M) T = pairing M (Sec.P l T) := Sec.selfadj l M T
  rw [flattened_block, flattened_block, flatten_pairing, flatten_pairing, hproj j,
    ← hproj i X] at hx
  exact hx

end Kpz.ThermalRegister
