import Kpz.Profile.ScatterBraidLaw
import Kpz.Profile.ScatterOrbitProjection

/-!
# The commutant on the four auxiliary spaces

Both pairs are cyclic for their two separate actions. The same
argument with elementary tensors then proves that a commuting
operator which fixes the fourfold highest vector is the identity.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound

namespace Kpz.Profile.Scatter

open Braid

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {d : ℕ} [NeZero d]
  {X Y Z T : Action ι d} {ξ : ι → ℂ}

lemma JointCyclic.scalar (h : JointCyclic X Y ξ) :
    Braid.Scalar ((auxHom ι ι).mapMatrix X) ((auxHom ι ι).mapMatrix Y)
      ((siteHom ι ι).mapMatrix X) ((siteHom ι ι).mapMatrix Y) (pairVector ξ ξ) := by
  intro J hJ h₁ h₂ h₃ h₄
  let K := Pencil.fixed J
  have hs {A : Action (ι × ι) d} (ha : Intertwines J A A) : Stable K A :=
    Pencil.stable_fixed fun i j => ha i j
  have hleft (A : Action ι d) (ha : Stable K ((auxHom ι ι).mapMatrix A)) :
      Stable (K.comap (tensorLeft ξ)) A := by
    intro i j v hv
    change pairVector (A i j *ᵥ v) ξ ∈ K
    rw [← pairVector_aux]
    exact ha i j _ hv
  have hright (v : ι → ℂ) (A : Action ι d) (ha : Stable K ((siteHom ι ι).mapMatrix A)) :
      Stable (K.comap (tensorRight v)) A := by
    intro i j w hw
    change pairVector v (A i j *ᵥ w) ∈ K
    rw [← pairVector_site]
    exact ha i j _ hw
  have hall (v w : ι → ℂ) : pairVector v w ∈ K := by
    have hl : pairVector v ξ ∈ K := h _ hJ (hleft _ (hs h₁)) (hleft _ (hs h₂)) v
    exact h _ hl (hright v _ (hs h₃)) (hright v _ (hs h₄)) w
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [one_mulVec]
  exact product_basis_full hall _

lemma Braid.Scalar.rotate (h : Braid.Scalar X Y Z T ξ) : Braid.Scalar Y Z T X ξ :=
  fun J hJ h₁ h₂ h₃ h₄ => h J hJ h₄ h₁ h₂ h₃

lemma Braid.Adjacent.rotate {P : ℂ → Matrix ι ι ℂ} (h : Braid.Adjacent X Y Z T ξ P) :
    Braid.Adjacent X Y T Z ξ P := ⟨h.shift, h.far, h.next, h.zero, h.inverse⟩

lemma ShiftExchange.extend {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] {η : κ → ℂ}
    {t : ℂ} {V : Matrix ι ι ℂ} (h : ShiftExchange X Y ξ t V)
    (f : Matrix ι ι ℂ →ₐ[ℂ] Matrix κ κ ℂ) (hf : f V *ᵥ η = η) :
    ShiftExchange (f.mapMatrix X) (f.mapMatrix Y) η t (f V) := by
  refine ⟨hf, ?_, ?_⟩
  · simpa only [map_add] using h.total.map f
  simpa only [map_mul, map_add, map_smul, map_one] using h.constant.map f

end Kpz.Profile.Scatter
