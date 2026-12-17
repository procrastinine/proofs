import Kpz.ThermalCurrent.VertexRootWeight
import Kpz.ThermalCurrent.VertexPowerFrame

/-!
# A highest column from a positive system

A simultaneous eigenvector of the Cartan operators in the maximal
chamber eigenspace is killed by every positive root. This permits a
test on the site without supplying its highest weight in advance.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Filter Kpz.ThermalRegister Kpz.ThermalVertex

variable {L I J : Type} [Fintype L] [Fintype I] [Fintype J]
    {m s t : ℕ} {ω ρ : L → ℝ} {ν : Fin (m+1) → L → ℝ}
    {P : PairSpectrum A V J} {root : J}


namespace RootFrame

open Reduction

omit [Fintype L] in
private theorem common_eigen (H : L → One d) (hh : ∀ a, (H a)ᴴ = H a)
    (hc : ∀ a b, Commute (H a) (H b)) (s : Finset L)
    (M : Submodule ℂ (One d)) (hm : M ≠ ⊥)
    (hp : ∀ a, ∀ X ∈ M, H a * X ∈ M) :
    ∃ X ∈ M, X ≠ 0 ∧ ∀ a ∈ s, ∃ c : ℝ, H a * X = (c:ℂ) • X := by
  classical
  induction s using Finset.induction_on generalizing M with
  | empty =>
    obtain ⟨X,hx,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm
    exact ⟨X,hx,hn,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨z,X,hx,hn,he⟩ := eigenvector hm (hp a)
    let F := Module.End.eigenspace (LinearMap.mulLeft ℂ (H a)) z
    have mem (Y : One d) : Y ∈ F ↔ H a * Y = z • Y :=
      Module.End.mem_eigenspace_iff
    have hm' : M ⊓ F ≠ ⊥ := by
      intro e
      have : X ∈ M ⊓ F := ⟨hx,(mem _).2 he⟩
      rw [e, Submodule.mem_bot] at this
      exact hn this
    have hp' (b) (Y) (hy : Y ∈ M ⊓ F) : H b * Y ∈ M ⊓ F := by
      refine ⟨hp b _ hy.1,(mem _).2 ?_⟩
      rw [← Matrix.mul_assoc,(hc a b).eq,Matrix.mul_assoc,(mem _).1 hy.2,Matrix.mul_smul]
    obtain ⟨Y,hy,hn',hw⟩ := ih _ hm' hp'
    refine ⟨Y,hy.1,hn',fun b hb => ?_⟩
    rcases mem_insert.mp hb with rfl | hb
    · exact ⟨z.re,by rw [real_eigen (hh _) hn he]; exact (mem _).1 hy.2⟩
    exact hw _ hb

variable {R : RootBasis V L J}

theorem highest [NeZero d] (h : RootFrame R ρ) : ∃ μ x, R.HighestColumn μ x := by
  classical
  obtain ⟨u,hu⟩ := h.chamber
  let H := R.linearH u
  let T := LinearMap.mulLeft ℂ H
  let S := {z | Module.End.HasEigenvalue T z}
  have hs : S.Nonempty := Module.End.exists_eigenvalue T
  obtain ⟨z,hz,hmax⟩ := Set.exists_max_image S Complex.re (Module.End.finite_hasEigenvalue T) hs
  let M := Module.End.eigenspace T z
  have mem (X : One d) : X ∈ M ↔ H * X = z • X := Module.End.mem_eigenspace_iff
  have hH (a b) : Commute (R.H a) (R.H b) := sub_eq_zero.mp (R.abelian _ _)
  have hp (a) (X) (hx : X ∈ M) : R.H a * X ∈ M := by
    have hc : Commute H (R.H a) :=
      Commute.sum_left _ _ _ (fun b _ => (hH b a).smul_left _)
    rw [mem,← Matrix.mul_assoc,hc.eq, Matrix.mul_assoc,(mem _).mp hx,Matrix.mul_smul]
  obtain ⟨X,hx,hn,hw⟩ := common_eigen R.H R.herm hH univ M hz hp
  choose μ he using (fun a => hw a (mem_univ a))
  have hr (j) : R.E j * X = 0 := by
    by_contra ha
    have ht : H * (R.E j * X) = ((R.values u j : ℂ) + z) • (R.E j * X) := by
      have hb : H * R.E j - R.E j * H = _ := R.linearH_eig u j
      rw [← Matrix.mul_assoc,sub_eq_iff_eq_add.mp hb,Matrix.add_mul,
        Matrix.smul_mul,Matrix.mul_assoc,(mem _).1 hx,Matrix.mul_smul,add_smul]
    have hl := hmax _ (Module.End.hasEigenvalue_of_hasEigenvector (x:=R.E j * X)
      (f:=T) ⟨Module.End.mem_eigenspace_iff.mpr ht,ha⟩)
    rw [Complex.add_re, Complex.ofReal_re] at hl
    exact (lt_add_of_pos_left _ (hu j)).not_ge hl
  obtain ⟨i,j,hij⟩ : ∃ i j, X i j ≠ 0 := by
    by_contra! he'
    exact hn (Matrix.ext he')
  let Y : Matrix (Fin d) Unit ℂ := Matrix.single j () 1
  refine ⟨μ,X * Y,?_,fun k => ?_,fun a => ?_⟩
  · intro hy
    have := congrArg (fun Z : Matrix (Fin d) Unit ℂ => Z i ()) hy
    simp [Y,Matrix.mul_apply,Matrix.single_apply,hij] at this
  · rw [← Matrix.mul_assoc,hr,Matrix.zero_mul]
  rw [← Matrix.mul_assoc,he,Matrix.smul_mul]

end RootFrame
end Kpz.ThermalCurrent
