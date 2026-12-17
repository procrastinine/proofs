import Kpz.Yangian.RationalSquare

/-!
# A rational square from a labeled pair spectrum

Changing a finite label type to consecutive indices preserves the
edge equations and the actual gate. Exchange parity on each block
is all the extra data needed to pass from a pair to a square.
-/

noncomputable section

open Matrix Kpz.LaxFamily

namespace Kpz.Yangian.PairSpectrum

variable {d N : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
  {J : Type*} [Fintype J] (S : PairSpectrum V V J)
  (ε : J → ℝ) (hs : ∀ j, swapM * S.P j = (ε j : ℂ) • S.P j)

def squareOn {K : Type*} [Fintype K] (e : K ≃ J) : TensorSquare V K where
  P i := S.P (e i)
  C i := 2 * S.x (e i)
  shift := 0
  ε i := ε (e i)
  complete := (e.sum_comp S.P).trans S.complete
  nonzero _ := S.nonzero _
  herm _ := S.herm _
  idem _ := S.idem _
  orth _ _ h := S.orth _ _ (e.injective.ne h)
  inv _ := S.inv _
  swap _ := hs _
  casimir i := by
    rw [show (2 * S.x (e i) - 0)/2 = S.x (e i) by ring]
    exact S.eig (e i)

variable {S ε} {K : Type*} [Fintype K] {r : J} {z : ℝ → J → ℂ}

lemma cost (e : K ≃ J) (i : K) : (S.squareOn ε hs e).pair.x i = S.x (e i) := by
  change (2 * S.x (e i) - 0)/2 = _
  ring

lemma edge (e : K ≃ J) {i j : K}
    (he : (S.squareOn ε hs e).pair.graph.Adj i j) : S.graph.Adj (e i) (e j) :=
  ⟨e.injective.ne he.1,he.2⟩

lemma Labels.on_square (h : S.Labels r z) (e : K ≃ J) :
    (S.squareOn ε hs e).pair.Labels (e.symm r) (fun u i => z u (e i)) where
  gaps := by
    intro i j he
    rw [cost,cost]
    exact h.gaps (edge hs e he)
  root_value u := by simp [h.root_value]
  ratios := by
    intro u i j he
    rw [cost,cost]
    exact h.ratios u (edge hs e he)

def Labels.square (h : S.Labels r z) (hsym : ε r = 1) : RationalSquare V where
  size := Fintype.card J
  S := S.squareOn ε hs (Fintype.equivFin J).symm
  root := Fintype.equivFin J r
  z u i := z u ((Fintype.equivFin J).symm i)
  labels := h.on_square hs _
  symmetric := by
    change ε ((Fintype.equivFin J).symm (Fintype.equivFin J r)) = 1
    simpa using hsym

lemma Labels.square_gate (h : S.Labels r z) (hsym : ε r = 1) (u : ℝ) :
    (h.square hs hsym).R u = S.op (z u) :=
  (Fintype.equivFin J).symm.sum_comp (fun i => z u i • S.P i)

end Kpz.Yangian.PairSpectrum
