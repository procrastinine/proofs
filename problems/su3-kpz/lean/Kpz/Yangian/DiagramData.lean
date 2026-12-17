import Kpz.Yangian.AdjointLabels
import Kpz.Yangian.HighestFunctional

/-!
# Based matrix root systems in Dynkin coordinates

A diagram specifies the Cartan pairings, the marks of the highest
root and the normalization of simple-root brackets. With these
conventions the simple coroot eigenvalues of a highest vector
are the entries of its Dynkin label.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily

namespace Kpz.Yangian

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {I J : Type*} [Fintype I] [Fintype J] {R : RootBasis V I J}
    {T S : Dynkin} {v : One d}

namespace Dynkin.Embedding

def node (e : S.Embedding T) (i : Fin S.rank) : Fin T.rank :=
  ⟨e.e (i.val+1)-1,by
    have := e.range (i.val+1) (by omega) i.isLt
    omega⟩

lemma node_val (e : S.Embedding T) (i : Fin S.rank) :
    (e.node i).val + 1 = e.e (i.val+1) := by
  have := e.range (i.val+1) (by omega) i.isLt
  dsimp [node]
  omega

lemma node_injective (e : S.Embedding T) : Function.Injective e.node := by
  intro i j hij
  have h : e.e (i.val+1) = e.e (j.val+1) := by rw [← e.node_val,← e.node_val,hij]
  have he := e.injective _ _ (by omega) i.isLt (by omega) j.isLt h
  exact Fin.ext (by omega)

end Dynkin.Embedding

/-- Matrix data for a named root system. -/
structure DiagramData (R : RootBasis V I J) (T : Dynkin)
    extends SimpleRoots R (Fin T.rank) where
  valid : T.Valid
  marks : ∀ i, m i θ = T.mark (i.val+1)
  entries : ∀ i j,
    R.values (R.rootWeight (α j)) (α i) =
      toSimpleRoots.scale i * (T.cartan (i.val+1) (j.val+1) : ℝ)
  normalized : ∀ i, adM (R.E (α i)) (R.F (α i)) = R.linearH (R.rootWeight (α i))

namespace DiagramData

variable (D : DiagramData R T) {f : Fin T.rank → ℕ}

lemma highest_pairing (i : Fin T.rank) :
    R.values (R.rootWeight D.θ) (D.α i) = T.label (i.val+1) * D.scale i := by
  rw [D.coordinates D.θ,R.values_sum,Dynkin.label,Int.cast_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [R.values_smul,D.marks,D.entries,Int.cast_mul,Int.cast_natCast]
  ring

lemma eigen_simple (H : D.HighestWeight f v) (i : Fin T.rank) :
    R.linearH (R.rootWeight (D.α i)) * v = ((f i : ℂ) * D.scale i) • v := by
  rw [H.eigen.linear]
  have he := (H.coefficients (D.α i)).trans (D.simple_value f i)
  have he' : ∑ a, R.rootWeight (D.α i) a * H.ν a = f i * D.scale i := by
    simpa only [RootBasis.rootWeight,RootBasis.values,mul_comm] using he
  rw [he',Complex.ofReal_mul,Complex.ofReal_natCast]

theorem exclude_adjoint (H : D.HighestWeight f v) (hV : 0 < V.cT)
    (ha : 1 ≤ T.adjoint) (hf : ∀ i, f i = if i.val+1 = T.adjoint then 1 else 0) :
    ¬ R.Commuting := by
  have hr := Dynkin.adjoint_rank D.valid ha
  let _ : Nontrivial (Fin T.rank) :=
    ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,by simp⟩⟩
  apply SimpleRoots.adjoint_exclusion H hV
  intro i
  rw [D.simple_value,D.highest_pairing,hf i,Dynkin.label_adjoint D.valid ha i]
  split <;> simp

end DiagramData

end Kpz.Yangian
