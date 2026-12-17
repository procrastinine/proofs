import Kpz.ThermalCurrent.VertexRootWeight
import Kpz.ThermalCurrent.VertexPowerBranch

/-!
# The dual product from register sectors

Vectorization identifies a register sector with a summand of the
tensor product with the dual. The scalar-commutant property transfers
across this identification. Its highest-weight decomposition then
follows from the common root coordinates.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent


namespace Reduction

open scoped ComplexOrder


open PairSpectrum

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {α : Type} [Fintype α] [DecidableEq α] {B : Rep G α}
    {I J F : Type} [Fintype I] [Fintype J] [Fintype F] {R : RootBasis V I J}
    {H : I → Mat α} {E : J → Mat α} {P : PairSpectrum V B F}

open Kpz.ThermalRegister PowerPair

def pull (M : PairM α α) : Module.End ℂ (Mat α) where
  toFun X := Matrix.of fun i j => (M *ᵥ flatten X) (i,j)
  map_add' X Y := by ext i j; simp only [map_add,mulVec_add,Matrix.of_apply,Pi.add_apply,Matrix.add_apply]
  map_smul' z X := by
    ext i j
    simp only [map_smul,mulVec_smul,Matrix.of_apply,Pi.smul_apply,Matrix.smul_apply,RingHom.id_apply]

omit [DecidableEq α] in
lemma flatten_pull (M : PairM α α) (X : Mat α) :
    flatten (pull M X) = M *ᵥ flatten X := by
  funext ⟨i,j⟩
  rfl

theorem end_irreducible [Nonempty α] (Sec : LaxData.Sectors B.T)
    (e : Fin (Sec.k+1) → ℝ)
    (he : ∀ i X, B.cas (Sec.P i X) = (e i:ℂ) • Sec.P i X) :
    (endSpectrum Sec e he).Irreducible := by
  intro j M hl hr hc
  have hp (b : Fin N) : pull M ∘ₗ adM (B.T b) = adM (B.T b) ∘ₗ pull M := by
    refine LinearMap.ext fun X => flatten_injective ?_
    rw [LinearMap.comp_apply,LinearMap.comp_apply,flatten_pull,← flatten_spin,← flatten_spin,
      flatten_pull,Matrix.mulVec_mulVec,(hc b).eq,Matrix.mulVec_mulVec]
  obtain ⟨z,hz⟩ := Sec.scalar j _ hp
  refine ⟨z,flatten_ext fun X => ?_⟩
  have hg := LinearMap.congr_fun hz X
  change Sec.P j (pull M (Sec.P j X)) = z • Sec.P j X at hg
  have hv := congrArg flatten hg
  rw [← endSpectrum_apply Sec e he,flatten_pull,← endSpectrum_apply Sec e he,
    Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hl,hr,map_smul,← endSpectrum_apply Sec e he] at hv
  rw [smul_mulVec]
  exact hv

lemma contra_lc (V : Rep G (Fin d)) (z : Fin N → ℂ) :
    (contra V).lc z = -(V.lc z)ᵀ := by
  simp only [Rep.lc_apply,contra,transpose_sum,transpose_smul,smul_neg,sum_neg_distrib]

theorem dual_matching (R : RootBasis V I J) :
    Matching R (contra V) (fun a => -(R.H a)ᵀ) (fun j => -(R.E j)ᵀ) where
  cartan a := by
    obtain ⟨z,hz⟩ := R.cartan a
    exact ⟨z,hz,by rw [contra_lc,hz]⟩
  positive j := by
    obtain ⟨z,hz⟩ := R.root j
    exact ⟨z,hz,by rw [contra_lc,hz]⟩

theorem dual_highest [NeZero d] [Nonempty J] {ρ : I → ℝ}
    (h : RootFrame R ρ) (Sec : LaxData.Sectors V.T) :
    ∃ wt, (dualSpectrum V Sec).HighestSectors R (fun a => -(R.H a)ᵀ)
      (fun j => -(R.E j)ᵀ) wt := by
  obtain ⟨u,hu⟩ := h.chamber
  exact (dual_matching R).highest_sectors h.positive.ne' hu (end_irreducible Sec _ _)


variable {n : ℕ} {W : Rep G (Fin n)} {U : RootBasis W I J}

theorem Matching.common (m : Matching R B H E) (m' : Matching U B H E)
    (hc : B.cT ≠ 0) :
    Matching R W U.H U.E where
  cartan a := by
    obtain ⟨z,hz,he⟩ := m.cartan a
    obtain ⟨w,hw,he'⟩ := m'.cartan a
    exact ⟨z,hz,by rw [B.lc_injective hc (he.trans he'.symm),hw]⟩
  positive i := by
    obtain ⟨z,hz,he⟩ := m.positive i
    obtain ⟨w,hw,he'⟩ := m'.positive i
    exact ⟨z,hz,by rw [B.lc_injective hc (he.trans he'.symm),hw]⟩

theorem Matching.product [NeZero d] [Nonempty α] [Nonempty J] {ρ : I → ℝ}
    (m : Matching R B H E) (h : RootFrame R ρ) :
    ∃ (F : Type) (_ : Fintype F) (P : PairSpectrum V B F) (wt : F → I → ℝ),
      P.HighestSectors R H E wt := by
  obtain ⟨u,hu⟩ := h.chamber
  obtain ⟨F,inst,P,hi⟩ := spectrum V B
  obtain ⟨wt,hw⟩ := m.highest_sectors h.positive.ne' hu hi
  exact ⟨F,inst,P,wt,hw⟩

end Reduction
end Kpz.ThermalCurrent
