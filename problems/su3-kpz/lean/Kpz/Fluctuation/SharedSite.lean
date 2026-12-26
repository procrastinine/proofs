import Kpz.Fluctuation.Incoming
import Kpz.Profile.ScatterLocalCrossing

/-!
# Two embeddings of the same spin

An auxiliary spin may already have interacted with earlier sites.
We keep track of it by an embedding of its matrix algebra. Passing
through the next site composes this embedding with unitary conjugation.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]

open Kpz.Profile Kpz.Profile.Scatter

variable {β : Type} [Fintype β] [DecidableEq β] [Nonempty β]
  {G : Gate α d} {X : Colours α d} {z : ℂ}

/-- The register generators transform like physical matrix units.
Their conditional mean is multiplied by one minus the squared
modulus of the generator coefficient in the gate. -/
structure Carries (G : Gate α d) (X : Colours α d) (z : ℂ) : Prop where
  charges : ∀ i j, G.ChargeGate (X i j) (eu i j) (1-((‖z‖^2:ℝ):ℂ))
  entries : ∀ i j, ∃ c : ℂ, ent G.R i j = c • 1 + z • X j i

omit [Nonempty α] [NeZero d] in
theorem Carries.conjugate (h : Carries G X z) (i j : Fin d) :
    G.Rᴴ * auxHom α (Fin d) (X i j) * G.R = update G X i j := by
  have hh := (h.charges i j).comm.eq
  rw [update,output,eq_sub_iff_add_eq,← Matrix.add_mul,← Matrix.mul_add,
    Matrix.mul_assoc,← hh,← Matrix.mul_assoc,G.unit_left,one_mul]

omit [Nonempty α] in
theorem Carries.mean (h : Carries G X z) (i j : Fin d) :
    ptrS (output G i j) = ptrS (siteHom α (Fin d) (eu i j)) + ((‖z‖^2:ℝ):ℂ) • X i j := by
  have hc := (h.charges i j).contract
  rw [h.conjugate,update,ptrS_sub,ptrS_add,ptrS_auxHom,sub_smul,one_smul] at hc
  rw [sub_eq_sub_iff_add_eq_add,add_assoc,add_right_inj] at hc
  exact hc.symm

def placed (f : Mat α →ₐ[ℂ] Mat β) (X : Colours α d) : Colours β d :=
  fun i j => f (X i j)

variable (f g : Mat α →ₐ[ℂ] Mat β) (hf : ∀ A, (f A)ᴴ = f Aᴴ) (hg : ∀ A, (g A)ᴴ = g Aᴴ)

omit [Nonempty α] [Nonempty β] [NeZero d] in
lemma trace_extend (A : Pair α d) :
    ptrS (Cut.extend (Fin d) f A) = f (ptrS A) := by
  rw [ptrS_eq_sum,ptrS_eq_sum,map_smul,map_sum]
  rfl

omit [Nonempty α] [Nonempty β] [NeZero d] in
theorem Carries.place (h : Carries G X z) :
    Carries (spectatorGate f hf G) (placed f X) z where
  charges i j := by
    have he := (h.charges i j).comm.map (Cut.extend (Fin d) f)
    rw [map_add,Cut.extend_auxHom,Cut.extend_siteHom] at he
    refine ⟨he,?_⟩
    change ptrS ((Cut.extend (Fin d) f G.R)ᴴ * auxHom β (Fin d) (f (X i j)) *
      Cut.extend (Fin d) f G.R) = _ • f (X i j)
    rw [Cut.extend_adj _ hf,← Cut.extend_auxHom,← map_mul,← map_mul,trace_extend,
      (h.charges i j).contract,map_smul]
  entries i j := by
    obtain ⟨c,hc⟩ := h.entries i j
    exact ⟨c,show f (ent G.R i j) = c • 1 + z • f (X j i) by
      rw [hc,map_add,map_smul,map_smul,map_one]⟩

omit [Nonempty α] [Nonempty β] in
theorem Carries.matched (h : Carries G X z) :
    Matched (spectatorGate f hf G) (spectatorGate g hg G) (placed f X) (placed g X) z where
  entries i j := by
    obtain ⟨c,hc⟩ := h.entries i j
    change f (ent G.R i j) - g (ent G.R i j) = z • (f (X j i)-g (X j i))
    rw [hc,map_add,map_add,map_smul,map_smul,map_smul,map_smul,map_one,map_one,
      add_sub_add_left_eq_sub,smul_sub]
  mean i j := by
    rw [ptrS_sub,(h.place f hf).mean,(h.place g hg).mean,add_sub_add_left_eq_sub,smul_sub]

end Kpz.Fluctuation
