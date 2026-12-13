module

public import Mbl.Heisenberg.Collar.Family

/-!
# Real parameters and the exact rotation

At a real choice of field and bonds the two changes of coordinates are
adjoints, and the correction to the energy is diagonal. The correction
vanishes for zero exchange even when the field shift is complex.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Collar

open Matrix Finset Mbl.Memory Spectral Rotation Rotation.CoreProblem
open scoped Matrix.Norms.L2Operator

variable {p : Base} {Λ Γ : Finset ℤ} {x : Point}

lemma RealPoint.scaled (hr : RealPoint x) (p : Base) (Λ : Finset ℤ) (i : ℤ) :
    IsSelfAdjoint (p.coeff x i • exchange Λ i) := by
  refine IsSelfAdjoint.smul ?_ (exchange_selfAdjoint _ _)
  simp [IsSelfAdjoint,Base.coeff,star_mul,hr.2,mul_comm]

lemma RealPoint.bare (hr : RealPoint x) (p : Base) (Λ : Finset ℤ) :
    p.bare Λ x = fieldOp Λ (p.ω + x.z.re • p.v) := by
  rw [field_linear,Complex.conj_eq_iff_re.mp hr.1]
  rfl

lemma RealPoint.model (hr : RealPoint x) (p : Base) (Λ : Finset ℤ) :
    IsSelfAdjoint (p.model Λ x) := by
  rw [Base.model_eq,hr.bare]
  refine IsSelfAdjoint.add (realDiag_hermitian _).isSelfAdjoint ?_
  rw [IsSelfAdjoint,Base.exchangePart,star_sum]
  exact sum_congr rfl fun i _ => hr.scaled p Λ i

lemma Base.exchange_zero (p : Base) (Λ : Finset ℤ) (hz : ∀ i, x.bond i = 0) :
    p.exchangePart Λ x = 0 := by
  simp [exchangePart,coeff,hz]

lemma Base.boundary_zero (p : Base) (k : Λ ⊆ Γ) (i : ℤ) (hz : x.bond i = 0) :
    p.boundary k i x = 0 := by
  simp [boundary,coeff,hz]

namespace Valid

variable (h : Valid p Λ) (hx : Allowed p.u x) (hr : RealPoint x)

include h hx in
lemma correction_zero (hz : ∀ i, x.bond i = 0) : p.correction Λ x = 0 := by
  have ha (i : Config Λ) : Commute (select {i}) (p.perturb Λ x) := by
    rw [Base.perturb,p.exchange_zero Λ hz,add_zero]
    exact (select_diag _ _).smul_right _
  obtain ⟨hf,hb⟩ := columns_identity (h.small hx) h.gaps ha
  rw [Base.correction,Base.backward,Base.forward,hb,hf,one_mul,mul_one,
    Base.model_eq,p.exchange_zero Λ hz,add_zero,sub_self]

include h hx hr

lemma forward_unitary : p.forward Λ x ∈ unitary (Op Λ) :=
  unitary_columns (h.small hx) h.gaps (hr.model p Λ)

lemma backward_star : p.backward Λ x = star (p.forward Λ x) :=
  rows_star (h.small hx) h.gaps (hr.model p Λ)

lemma positive (i : Config Λ) :
    ∃ t : ℝ, 7/8 ≤ t ∧ p.forward Λ x i i = (t:ℂ) :=
  canonical_diagonal (h.small hx) h.gaps (hr.model p Λ) i

lemma diagonal :
    ∃ E : Config Λ → ℝ, coords (p.forward Λ x) (p.model Λ x) = realDiag E :=
  diagonal_columns (h.small hx) h.gaps (hr.model p Λ)

lemma correction_eq :
    p.correction Λ x = coords (p.forward Λ x) (p.model Λ x) - p.bare Λ x := by
  rw [Base.correction,h.backward_star hx hr,coords]

lemma correction_diag : ∃ E : Config Λ → ℝ, p.correction Λ x = realDiag E := by
  obtain ⟨E,hE⟩ := h.diagonal hx hr
  refine ⟨fun i => E i - energy Λ 1 (p.ω + x.z.re • p.v) i,?_⟩
  rw [h.correction_eq hx hr,hE,hr.bare]
  simp only [fieldOp,realDiag,Matrix.diagonal_sub,Complex.ofReal_sub]

lemma correction_adjoint : IsSelfAdjoint (p.correction Λ x) := by
  obtain ⟨E,hE⟩ := h.correction_diag hx hr
  rw [hE]
  exact (realDiag_hermitian _).isSelfAdjoint

lemma boundary_eq (k : Λ ⊆ Γ) (i : ℤ) :
    p.boundary k i x = coords (embed k (p.forward Λ x)) (p.coeff x i • exchange Γ i) := by
  rw [Base.boundary,h.backward_star hx hr,map_star,coords]

lemma boundary_adjoint (k : Λ ⊆ Γ) (i : ℤ) : IsSelfAdjoint (p.boundary k i x) := by
  rw [h.boundary_eq hx hr,coords]
  simpa only [star_star] using (hr.scaled p Γ i).conjugate (star (embed k (p.forward Λ x)))

end Valid

end Mbl.Heisenberg.Collar
