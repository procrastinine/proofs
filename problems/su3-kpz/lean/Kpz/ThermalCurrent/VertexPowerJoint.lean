import Kpz.ThermalCurrent.VertexPowerTransfer
import Kpz.ThermalCurrent.VertexPowerFrame

/-!
# The spectrum from highest weights

The two single-site Casimirs and the joint highest weight determine
the eigenvalue of the interaction on each irreducible sector. Only
the first factor needs a full system of positive root matrices.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

namespace PowerPair

variable {I J : Type} [Fintype I] [Fintype J] {K : ℕ}
    {R : RootBasis V I J} {x : Matrix (Fin d) Unit ℂ} {ν : I → ℝ}

open PairSpectrum

variable {B : Rep G α} {F : Type} [Fintype F] {wt : F → I → ℝ}
    {P : PairSpectrum V B F} {H : I → Mat α} {E : J → Mat α} {ρ : I → ℝ}

variable [Nonempty J] [NeZero d] [Nonempty α]

theorem eigen (h : RootFrame R ρ) (D : P.HighestSectors R H E wt)
    (j : F) : P.x j = (rootCasimir ρ (wt j) - ((N:ℝ)*V.cT + N*B.cT))/2 := by
  obtain ⟨L,hl,ht,hc⟩ := action V B h.positive.ne'
  obtain ⟨X,hx,hj,he⟩ := D.source j
  have hm := joint_eigen P j hj
  simp only [← ht] at hm
  rw [split R L] at hm
  have hH (a : I) : L (R.H a) * X = (wt j a : ℂ) • X := by
    obtain ⟨z,hz,hz'⟩ := D.cartan a
    rw [← hz,hl,hz,hz']
    exact D.weight j X hj he a
  have hE (i : J) : L (R.E i) * X = 0 := by
    obtain ⟨z,hz,hz'⟩ := D.positive i
    rw [← hz,hl,hz,hz']
    exact he i
  have hF (i : J) : adM (L (R.E i)) (L (R.F i)) =
      ∑ a, (R.rootWeight i a:ℂ) • L (R.H a) := by
    rw [← hc _ (R.root i) _ (R.F_mem i),h.coroot,RootBasis.linearH,map_sum]
    exact Finset.sum_congr rfl fun _ _ => map_smul _ _ _
  have hs := PowerWords.highest_eigenvalue hx hm hH hE hF h.half
  unfold rootCasimir
  linarith only [hs]

end PowerPair
end Kpz.ThermalCurrent
