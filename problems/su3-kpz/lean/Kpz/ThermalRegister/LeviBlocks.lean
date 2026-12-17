import Kpz.ThermalCurrent.VertexRootWeight
import Kpz.ThermalRegister.LeviEigen

/-!
# Highest vectors of a restricted representation

A nonzero invariant corner contains a common Cartan eigenvector.
Choose one maximizing a positive linear combination of Cartan
eigenvalues. Every raising operator preserving the corner must
annihilate it. On an irreducible corner, a commuting operator is
determined by its action on this one vector.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.ThermalCurrent Kpz.CurrentBound
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister.Casimir

variable {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin n)} {S : Setting N d}
variable {L J : Type} [Fintype L] [Fintype J] {R : RootBasis V L J}
  {ρ ω η : L → ℝ} {x : Fin N → ℝ} {s : ℝ} {X : Matrix (Fin n) Unit ℂ}

open Kpz.ThermalCurrent.Reduction

variable {P : One n}

lemma common_weight (R : RootBasis V L J) (t : Finset L)
    (M : Submodule ℂ (One n)) (hn : M ≠ ⊥)
    (hs : ∀ a, ∀ Y ∈ M, R.H a * Y ∈ M) :
    ∃ Y ∈ M, Y ≠ 0 ∧ ∀ a ∈ t, ∃ c : ℝ, R.H a * Y = (c:ℂ) • Y := by
  classical
  induction t using Finset.induction_on generalizing M with
  | empty =>
    obtain ⟨Y,hy,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    exact ⟨Y,hy,hn,by simp⟩
  | @insert a t _ ih =>
    obtain ⟨z,Z,hz,hz',he⟩ := eigenvector hn (hs a)
    let D := M ⊓ Module.End.eigenspace (LinearMap.mulLeft ℂ (R.H a)) z
    have hd (Y : One n) : Y ∈ D ↔ Y ∈ M ∧ R.H a * Y = z • Y :=
      Submodule.mem_inf.trans (and_congr_right fun _ => Module.End.mem_eigenspace_iff)
    have hne : D ≠ ⊥ := by
      intro h
      have hh := (hd Z).mpr ⟨hz,he⟩
      rw [h,Submodule.mem_bot] at hh
      exact hz' hh
    have hst (b : L) (Y : One n) (hy : Y ∈ D) : R.H b * Y ∈ D := by
      obtain ⟨hy,h⟩ := (hd Y).mp hy
      have hc := R.abelian a b
      rw [ad_apply,sub_eq_zero] at hc
      exact (hd _).mpr ⟨hs b Y hy,by rw [← Matrix.mul_assoc,hc,Matrix.mul_assoc,h,
        mul_smul_comm]⟩
    obtain ⟨Y,hy,hn',hY⟩ := ih D hne hst
    obtain ⟨hy,ha⟩ := (hd Y).mp hy
    refine ⟨Y,hy,hn',fun b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl|hb
    · exact ⟨z.re,by rw [real_eigen (R.herm _) hz' he,ha]⟩
    exact hY b hb

lemma weight_linearH {Y : One n}
    (ht : ∀ a, R.H a * Y = (η a:ℂ) • Y) (u : L → ℝ) :
    R.linearH u * Y = ((u ⬝ᵥ η:ℝ):ℂ) • Y := by
  simp only [RootBasis.linearH,Finset.sum_mul,smul_mul_assoc,ht,smul_smul,
    dotProduct,Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_smul]

lemma weight_corner (R : RootBasis V L J) (hp : P*P=P) (hn : P ≠ 0)
    (ht : ∀ a, Commute P (R.H a)) :
    ∃ (η : L → ℝ) (Y : One n), P*Y=Y ∧ Y ≠ 0 ∧
      ∀ a, R.H a * Y = (η a:ℂ) • Y := by
  let M := Module.End.eigenspace (LinearMap.mulLeft ℂ P) 1
  have hm (Y : One n) : Y ∈ M ↔ P * Y = Y := by
    rw [show M = _ from rfl,Module.End.mem_eigenspace_iff,one_smul]
    rfl
  have hne : M ≠ ⊥ := by
    intro h
    have hh := (hm P).mpr hp
    rw [h,Submodule.mem_bot] at hh
    exact hn hh
  obtain ⟨Y,hy,hn',hY⟩ := common_weight R univ M hne (fun a X hx =>
    (hm _).mpr (by rw [← Matrix.mul_assoc,(ht a).eq,Matrix.mul_assoc,(hm X).mp hx]))
  choose η he using (fun a => hY a (mem_univ a))
  exact ⟨η,Y,(hm Y).mp hy,hn',he⟩

theorem highest_corner (R : RootBasis V L J) (ω : L → ℝ)
    {u : L → ℝ} (hu : ∀ j, 0 < R.values u j)
    (hp : P*P=P) (hn : P ≠ 0) (ht : ∀ a, Commute P (R.H a))
    (hr : ∀ j, R.values ω j = 0 → Commute P (R.E j)) :
    ∃ (η : L → ℝ) (Y : One n), P*Y=Y ∧ Y ≠ 0 ∧
      (∀ a, R.H a * Y = (η a:ℂ) • Y) ∧ ∀ j, R.values ω j = 0 → R.E j * Y = 0 := by
  let T : Set ℂ := {z | ∃ (η : L → ℝ) (Y : One n), P*Y=Y ∧ Y ≠ 0 ∧
    (∀ a, R.H a * Y = (η a:ℂ) • Y) ∧ R.linearH u * Y = z • Y}
  have hf : T.Finite := by
    apply (Module.End.finite_hasEigenvalue (LinearMap.mulLeft ℂ (R.linearH u))).subset
    rintro z ⟨_,Y,_,hn,_,he⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector (x:=Y)
      ⟨Module.End.mem_eigenspace_iff.mpr he,hn⟩
  have he : T.Nonempty := by
    obtain ⟨η,Y,hy,hy',hY⟩ := weight_corner R hp hn ht
    exact ⟨_,η,Y,hy,hy',hY,weight_linearH hY u⟩
  obtain ⟨z,⟨η,Y,hy,hy',hY,hz⟩,hm⟩ := Set.exists_max_image T Complex.re hf he
  refine ⟨η,Y,hy,hy',hY,fun j hj => ?_⟩
  by_contra h
  have hE : R.E j * Y ≠ 0 := h
  have hP : P*(R.E j * Y) = R.E j * Y := by
    rw [← Matrix.mul_assoc,(hr _ hj).eq,Matrix.mul_assoc,hy]
  have hw (a : L) : R.H a * (R.E j * Y) =
      (((R.rootWeight j + η) a:ℝ):ℂ) • (R.E j * Y) := by
    have ha := R.eig a j
    rw [ad_apply,sub_eq_iff_eq_add] at ha
    rw [← Matrix.mul_assoc,ha,add_mul,smul_mul_assoc,Matrix.mul_assoc,hY,mul_smul_comm,
      Pi.add_apply,Complex.ofReal_add,add_smul]
    rfl
  have hv : ((R.values u j:ℂ) + z) ∈ T := by
    have ha := R.linearH_eig u j
    rw [ad_apply,sub_eq_iff_eq_add] at ha
    refine ⟨_,_,hP,hE,hw,?_⟩
    rw [← Matrix.mul_assoc,ha,add_mul,smul_mul_assoc,Matrix.mul_assoc,hz,
      mul_smul_comm,add_smul]
  have hh := hm _ hv
  rw [Complex.add_re,Complex.ofReal_re] at hh
  linarith [hu j]

end Kpz.ThermalRegister.Casimir
