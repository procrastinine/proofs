import Kpz.Profile.WaveExchangeCompression

/-!
# The compressed exchange equation
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Filter Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily
open scoped Matrix.Norms.L2Operator Topology Kronecker ComplexConjugate

namespace Kpz.Profile.Scatter

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] {d a s t : ℕ}


namespace RectangleModule
variable (U : RectangleModule ι d a t) (R : RectangleModule κ d a s)

/-- The functional equation for an operator on the second register after
fixing a highest vector on the first. -/
def residue (p : Transfer d a) (D : Matrix κ κ ℂ) :=
  (s:ℂ) • (R.step p * D - D * R.step p) -
    ∑ k, (R.X p.src k * D - D * R.X p.src k) * R.X k p.dst

def TopEquation (z : ℂ) (D : Matrix κ κ ℂ) : Prop :=
  D *ᵥ R.ξ = R.ξ ∧ ∀ p, z • (D * R.step p) = R.residue p D

def InvariantPair (M : Matrix (ι × κ) (ι × κ) ℂ) : Prop :=
  ∀ i j, Commute M (auxHom ι κ (U.X i j) + siteHom ι κ (R.X i j))

variable {U R} {M : Matrix (ι × κ) (ι × κ) ℂ}

lemma InvariantPair.aux (h : U.InvariantPair R M) (i k : Fin d) (hi : i.val < a) :
    U.compressTop (M * auxHom ι κ (U.X i k)) =
      (if i=k then (t:ℂ) • U.compressTop M else 0) +
      (R.X i k * U.compressTop M - U.compressTop M * R.X i k) := by
  let F := topColumn κ U.ξ
  have he := congrArg (fun V => Fᴴ * V * F) (h i k).eq
  simp only [Matrix.mul_add,Matrix.add_mul,← Matrix.mul_assoc] at he
  rw [U.topColumn_inside _ _ hi,topColumn_site_adjoint] at he
  have hg : Fᴴ * M * siteHom ι κ (R.X i k) * F = U.compressTop M * R.X i k := by
    rw [Matrix.mul_assoc _ (siteHom _ _ _),topColumn_site,← Matrix.mul_assoc]
    rfl
  rw [hg] at he
  rw [compressTop,← Matrix.mul_assoc]
  unfold compressTop
  by_cases e : i=k
  · simp only [e, ite_true, Matrix.smul_mul] at he ⊢
    rw [Matrix.mul_assoc (R.X k k),Matrix.mul_assoc (R.X k k)] at he
    dsimp only [F,compressTop] at he
    linear_combination (norm := module) he
  · simp only [ite_eq_right e, Matrix.zero_mul] at he ⊢
    rw [Matrix.mul_assoc (R.X i k),Matrix.mul_assoc (R.X i k)] at he
    dsimp only [F,compressTop] at he
    linear_combination (norm := module) he

lemma compressTop_site_right (U : RectangleModule ι d a t) (M : Matrix (ι × κ) (ι × κ) ℂ)
    (Y : Matrix κ κ ℂ) :
    U.compressTop (M * siteHom ι κ Y) = U.compressTop M * Y := by
  rw [compressTop, compressTop,← Matrix.mul_assoc, Matrix.mul_assoc _ (siteHom _ _ _),
    topColumn_site,← Matrix.mul_assoc]

def mixedBlock (U : RectangleModule ι d a t) (R : RectangleModule κ d a s) (i j : Fin d) :=
  ∑ k, auxHom ι κ (U.X i k) * siteHom ι κ (R.X k j)

lemma InvariantPair.mixed (h : U.InvariantPair R M) (p : Transfer d a) :
    U.compressTop (M * U.mixedBlock R p.src p.dst) =
      (t:ℂ) • (U.compressTop M * R.step p) +
      ∑ k, (R.X p.src k * U.compressTop M - U.compressTop M * R.X p.src k) * R.X k p.dst := by
  rw [mixedBlock,Matrix.mul_sum]
  have hs (F : Fin d → Matrix (ι × κ) (ι × κ) ℂ) :
      U.compressTop (∑ k, F k) = ∑ k, U.compressTop (F k) := by
    simp only [compressTop,Matrix.mul_sum,Matrix.sum_mul]
  rw [hs]
  simp only [← Matrix.mul_assoc, compressTop_site_right, h.aux _ _ p.inside, Matrix.add_mul,
    sum_add_distrib, ite_mul, Matrix.zero_mul, Matrix.smul_mul, sum_ite_eq,mem_univ,ite_true]
  rfl

end RectangleModule


end Kpz.Profile.Scatter
