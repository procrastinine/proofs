module

public import Mbl.Heisenberg.Collar.Real
public import Mbl.Heisenberg.Assembly.Conservation

/-!
# Spin symmetry of an isolated rotation

The diagonalization respects the total number of up spins, including
after embedding in a larger interval. The energy correction commutes
with every individual spin, and a boundary term can act only on its
rotating interval and the two ends of its bond.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Collar

open Matrix Finset Mbl.Memory Spectral Rotation Rotation.CoreProblem
open scoped Matrix.Norms.L2Operator

variable {p : Base} {Λ Γ : Finset ℤ} {x : Point}

lemma total_diag (Λ : Finset ℤ) : ∃ f : Config Λ → ℝ, totalUp Λ = realDiag f := by
  obtain ⟨m,hm⟩ := Λ.bddAbove
  exact ⟨count Λ m,totalUp_eq_left _ _ (fun _ hi => hm hi)⟩

lemma total_star (Λ : Finset ℤ) : star (totalUp Λ) = totalUp Λ := by
  obtain ⟨f,hf⟩ := total_diag Λ
  rw [hf]
  exact realDiag_hermitian f

lemma Base.perturb_commute (p : Base) (Λ : Finset ℤ) (x : Point) :
    Commute (p.perturb Λ x) (totalUp Λ) := by
  unfold perturb
  apply Commute.add_left
  · obtain ⟨f,hf⟩ := total_diag Λ
    rw [hf]
    exact (diag_commute _ _).smul_left _
  · exact Commute.sum_left _ _ _ fun i _ => (exchange_total _ _).smul_left _

lemma Valid.forward_commute (h : Valid p Λ) (hx : Allowed p.u x) :
    Commute (p.forward Λ x) (totalUp Λ) := by
  obtain ⟨f,hf⟩ := total_diag Λ
  have ha := p.perturb_commute Λ x
  rw [hf] at ha ⊢
  exact columns_conserve (h.small hx) h.gaps ha

structure Observable (A : Op Λ) : Prop where
  adjoint : IsSelfAdjoint A
  conserve : Commute A (totalUp Λ)

namespace Observable

variable {A B : Op Λ}

lemma zero (Λ : Finset ℤ) : Observable (0 : Op Λ) :=
  ⟨IsSelfAdjoint.zero _,Commute.zero_left _⟩

lemma add (h : Observable A) (k : Observable B) : Observable (A+B) :=
  ⟨h.adjoint.add k.adjoint,h.conserve.add_left k.conserve⟩

lemma sub (h : Observable A) (k : Observable B) : Observable (A-B) :=
  ⟨h.adjoint.sub k.adjoint,h.conserve.sub_left k.conserve⟩

lemma lift (h : Observable A) (k : Λ ⊆ Γ) : Observable (embed k A) :=
  ⟨h.adjoint.map (embed k),embed_total k h.conserve⟩

end Observable

namespace Valid

variable (h : Valid p Λ) (hx : Allowed p.u x) (hr : RealPoint x)
include h hx hr

lemma correction_observable : Observable (p.correction Λ x) := by
  refine ⟨h.correction_adjoint hx hr,?_⟩
  obtain ⟨E,hE⟩ := h.correction_diag hx hr
  obtain ⟨f,hf⟩ := total_diag Λ
  rw [hf,hE]
  exact diag_commute _ _

lemma correction_control (k : Λ ⊆ Γ) (i : ℤ) :
    Commute (embed k (p.correction Λ x)) (Z Γ i) := by
  obtain ⟨E,hE⟩ := h.correction_diag hx hr
  rw [hE,realDiag,embed_diagonal,Z]
  split
  · exact Rotation.diagonal_commute _ _
  · exact Commute.zero_right _

lemma boundary_observable (k : Λ ⊆ Γ) (i : ℤ) : Observable (p.boundary k i x) := by
  refine ⟨h.boundary_adjoint hx hr k i,?_⟩
  have hf := embed_total k (h.forward_commute hx)
  have hb := hf.star_star
  rw [total_star] at hb
  rw [h.boundary_eq hx hr,coords]
  exact (hb.mul_left ((exchange_total _ _).smul_left _)).mul_left hf

end Valid

lemma Base.boundary_control (p : Base) (x : Point) (k : Λ ⊆ Γ) {i j : ℤ}
    (hj : j ∉ Λ) (he : j ∉ ({i,i+1} : Finset ℤ)) :
    Commute (p.boundary k i x) (Z Γ j) := by
  have hc (A : Op Λ) := (embed_supported k A).commute (Z_supported Γ j)
    (disjoint_singleton_right.mpr hj)
  have hd := (exchange_supported Γ i).commute (Z_supported Γ j)
    (disjoint_singleton_right.mpr he)
  exact ((hc _).mul_left (hd.smul_left _)).mul_left (hc _)

end Mbl.Heisenberg.Collar
