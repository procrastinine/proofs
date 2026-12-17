import Kpz.ThermalCurrent.VertexRootPull

/-!
# The register sectors from the dual product

In a multiplicity-free product with the dual, the irreducible
summands give mutually inequivalent register sectors. The summand
containing the identity consists of scalar matrices, and we number
it first.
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

open Kpz.ThermalRegister

theorem pull_sum (Q : PairSpectrum B (contra B) F) :
    ∑ i, pull (Q.P i) = LinearMap.id := by
  refine LinearMap.ext fun X => flatten_injective ?_
  rw [LinearMap.sum_apply,map_sum,LinearMap.id_apply]
  simp only [flatten_pull,← sum_mulVec,Q.complete,one_mulVec]

theorem scalar_sector [Nonempty α] (Q : PairSpectrum B (contra B) F) (hi : Q.Irreducible) :
    ∃ j, LinearMap.range (pull (Q.P j)) = Submodule.span ℂ {1} := by
  obtain ⟨j,hj⟩ : ∃ j, pull (Q.P j) 1 ≠ 0 := by
    by_contra! hh
    have he := LinearMap.congr_fun (pull_sum Q) 1
    rw [LinearMap.sum_apply,LinearMap.id_apply] at he
    simp only [hh,sum_const_zero] at he
    exact one_ne_zero he.symm
  obtain ⟨z,hz⟩ := B.irred (pull (Q.P j) 1) (by
    intro b
    have he := LinearMap.congr_fun (pull_comm b (Q.inv j b)) 1
    simp only [LinearMap.comp_apply,ad_apply,mul_one,one_mul,sub_self,map_zero] at he
    exact (sub_eq_zero.mp he.symm).symm)
  have hn : z ≠ 0 := fun he => hj (by rw [hz,he,zero_smul])
  have hp : (1:Mat α) ∈ LinearMap.range (pull (Q.P j)) := by
    refine ⟨z⁻¹ • 1,?_⟩
    rw [map_smul,hz,inv_smul_smul₀ hn]
  have hs : Submodule.span ℂ ({1} : Set (Mat α)) ≤ LinearMap.range (pull (Q.P j)) :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hp)
  refine ⟨j,?_⟩
  have hi' : Block (fun i => siteL B i + siteR (contra B) i) (Q.P j) :=
    ⟨Q.nonzero _,Q.herm _,Q.idem _,Q.inv _,hi j⟩
  have hg (b : Fin N) (X : Mat α) (hx : X ∈ Submodule.span ℂ ({1}:Set (Mat α))) :
      adM (B.T b) X ∈ Submodule.span ℂ ({1}:Set (Mat α)) := by
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
    simp [ad_apply]
  exact ((pull_irred hi' _ hs hg).resolve_left
    (by rw [Submodule.span_singleton_eq_bot]; exact one_ne_zero)).symm

variable {Q : PairSpectrum V (contra V) F} {wt : F → I → ℝ}
    {C : I → One d} {D : J → One d}

lemma pull_inequivalent (q : Q.HighestSectors R C D wt) (hw : Function.Injective wt)
    {j k : F} (hne : j ≠ k) (φ : Module.End ℂ (One d))
    (hc : ∀ b, φ ∘ₗ adM (V.T b) = adM (V.T b) ∘ₗ φ) :
    pull (Q.P k) ∘ₗ φ ∘ₗ pull (Q.P j) = 0 := by
  have hz : Q.P k * (asPair φ * Q.P j) = 0 := by
    apply no_map q (hw.ne hne.symm)
    · rw [← mul_assoc,Q.idem]
    · rw [mul_assoc,mul_assoc,Q.idem]
    intro b
    exact (Q.inv k b).mul_left ((push_comm b (hc b)).mul_left (Q.inv j b))
  have he := congrArg pull hz
  rw [pull_mul,pull_mul,pull_eq,pull_zero] at he
  exact he

theorem sectors [NeZero d] (q : Q.HighestSectors R C D wt) (hw : Function.Injective wt) :
    Nonempty (LaxData.Sectors V.T) := by
  classical
  obtain ⟨j,hj⟩ := scalar_sector Q q.irreducible
  let n := Fintype.card F - 1
  have hn : Fintype.card F = n+1 := by
    have := Fintype.card_pos_iff.mpr (show Nonempty F from ⟨j⟩)
    omega
  let f : F ≃ Fin (n+1) := Fintype.equivFinOfCardEq hn
  let g : Fin (n+1) ≃ F := f.symm.trans (Equiv.swap (f.symm 0) j)
  have hg : g 0 = j := Equiv.swap_apply_left _ _
  refine ⟨{ k := n, P := fun i => pull (Q.P (g i))
            idem := fun i => by rw [← pull_mul,Q.idem]
            orth := fun i l h => by rw [← pull_mul,Q.orth _ _ (g.injective.ne h),pull_zero]
            sum := (g.sum_comp (fun j => pull (Q.P j))).trans (pull_sum Q)
            selfadj := fun i => pull_self (Q.herm (g i))
            equivariant := fun i b => pull_comm b (Q.inv (g i) b)
            range_zero := by rw [hg]; exact hj
            nonzero := fun i he => Q.nonzero (g i) (by rw [← asPair_pull (Q.P (g i)),he,asPair_zero])
            irred := fun i => pull_irred (block (j:=g i) q.irreducible)
            inequiv := fun i l h => pull_inequivalent q hw (g.injective.ne h) }⟩


theorem register [NeZero d] [Nonempty J] {ω ρ : I → ℝ} {s : ℕ}
    {x : Matrix (Fin d) Unit ℂ} (h : RootFrame R ρ) (hs : 1 ≤ s)
    (hx : R.HighestColumn ((s:ℝ) • ω) x)
    (hm : ∀ η, Module.finrank ℂ (PowerPair.DualLevi R ω η) ≤ 1) :
    Nonempty (LaxData.Sectors V.T) := by
  obtain ⟨F,inst,Q,wt,q⟩ := (dual_matching R).product h
  refine sectors q (PowerPair.distinct h hx q ?_)
  intro η
  rw [PowerPair.levi_same (U:=R) rfl hs]
  exact hm η

end Reduction
end Kpz.ThermalCurrent
