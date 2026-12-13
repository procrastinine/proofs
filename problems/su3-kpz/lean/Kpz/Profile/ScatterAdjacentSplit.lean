import Kpz.Profile.ScatterAdjacentWeights
import Kpz.Profile.ScatterOrbitHighest
import Kpz.Profile.ScatterOrbitTrace

/-!
# The two products at the fusion endpoint

The joint highest-weight classification and the cyclic inclusion give
a choice between the horizontal and vertical products on every nonzero
invariant space. A rectangle of zero width or of height zero or d is
allowed in either product.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound

namespace Kpz.Profile.Scatter.RectangleModule

variable {ι κ μ ν σ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] [Fintype μ] [DecidableEq μ] [Nonempty μ]
  [Fintype ν] [DecidableEq ν] [Nonempty ν] [Fintype σ] [DecidableEq σ] [Nonempty σ]
  {d a s b t c r : ℕ} [NeZero d]

abbrev tensorPencil (A : RectangleModule κ d b t) (B : RectangleModule μ d c r) :=
  pencil ((auxHom κ μ).mapMatrix A.centered) ((siteHom κ μ).mapMatrix B.centered)

variable (R : RectangleModule ι d a s) (ha₀ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s)

abbrev adjacentPencil := pencil R.plusSpin R.minusSpin

lemma centered_weight (A : RectangleModule κ d b t) (hb : b ≤ d) :
    centeredWeight (d := d) (t+b) b = fun i => ((A.evaluation hb).weight i:ℂ) :=
  funext (centeredWeight_rect b t)

include ha₀ ha hs in
set_option maxHeartbeats 800000 in
lemma contains_product (A : RectangleModule κ d b t) (B : RectangleModule μ d c r)
    (hb : b ≤ d) (hc : c ≤ d) (ht : (s+a)+1 = t+b) (hr : (s+a)-1 = r+c)
    {W : Submodule ℂ (ι × ι → ℂ)} {v : ι × ι → ℂ}
    (hw : Stable W R.adjacentPencil.S) (hw' : Stable W R.adjacentPencil.C)
    (hv : v ∈ W) (hv₀ : v ≠ 0)
    (hx : Extremal R.plusSpin v (centeredWeight ((s+a)+1) b))
    (hy : Extremal R.minusSpin v (centeredWeight ((s+a)-1) c)) :
    R.adjacentPencil.Contains (A.tensorPencil B) W := by
  have hn : 1 ≤ s + a := by omega
  have h₁ : (halfWidth b t:ℂ) = ((halfWidth a s - 1/2:ℝ):ℂ) + 1 := by
    have he : ((t:ℂ)+b) = (s:ℂ)+a+1 := by exact_mod_cast ht.symm
    rw [halfWidth,halfWidth]
    push_cast
    linear_combination he / 2
  have h₂ : (halfWidth c r:ℂ) = ((halfWidth a s - 1/2:ℝ):ℂ) := by
    have he : ((r:ℂ)+c+1) = (s:ℂ)+a := by exact_mod_cast (show r+c+1 = s+a by omega)
    rw [halfWidth,halfWidth]
    push_cast
    linear_combination he / 2
  have hne : (halfWidth b t:ℂ)^2 ≠ (halfWidth c r:ℂ)^2 := by
    rw [h₁,h₂, ← sub_ne_zero]
    have he : (((halfWidth a s - 1/2:ℝ):ℂ) + 1)^2 -
        ((halfWidth a s - 1/2:ℝ):ℂ)^2 = (s:ℂ)+a := by
      rw [halfWidth]; push_cast; ring
    rw [he]
    exact_mod_cast (show s+a ≠ 0 by omega)
  rw [ht, A.centered_weight hb] at hx
  rw [hr, B.centered_weight hc] at hy
  obtain ⟨hh,hk⟩ := R.plus_minus_adjoint ha₀ ha
  obtain ⟨ht',hr'⟩ := R.plus_minus_square ha₀ ha
  rw [← h₁] at ht'
  rw [← h₂] at hr'
  obtain ⟨hl,hm,hi⟩ := R.adjacent_actions ha₀ ha
  exact (A.evaluation hb).product_embedding (B.evaluation hc) hne hh hk ht' hr'
    hl hm hi hw hw' hv hv₀ hx hy

include ha₀ ha hs in
set_option maxHeartbeats 800000 in
theorem adjacent_splits
    (A : RectangleModule κ d a (s+1)) (B : RectangleModule μ d a (s-1))
    (C : RectangleModule ν d (a+1) s) (D : RectangleModule σ d (a-1) s) :
    R.adjacentPencil.Splits (A.tensorPencil B) (C.tensorPencil D) := by
  intro W hw h₁ h₂
  have hu : IsUnit (R.plusSpin + R.minusSpin) := by
    rw [R.plus_minus_sum]
    exact R.pairZ_unit ha₀ ha
  obtain ⟨hx,hy⟩ := stable_both hu (R.plus_minus_square ha₀ ha).2 h₁ h₂
  obtain ⟨v,hv,hv₀,h⟩ := R.adjacent_highest ha₀ ha hs hw hx hy
  rcases h with ⟨hp,hq⟩ | ⟨hp,hq⟩
  · exact Or.inl (R.contains_product ha₀ ha hs A B ha.le ha.le (by omega) (by omega)
      h₁ h₂ hv hv₀ hp hq)
  exact Or.inr (R.contains_product ha₀ ha hs C D (by omega) (by omega) (by omega) (by omega)
    h₁ h₂ hv hv₀ hp hq)

end Kpz.Profile.Scatter.RectangleModule
