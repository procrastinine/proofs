module

public import Mbl.Heisenberg.Collar.Real

/-!
# Independence of the unperturbed field

The formula along a complex line uses the initial energies to define
its spectral projections. At a real parameter the same matrix can be
diagonalized using the displaced energies whenever these obey the gap
condition. The positive diagonal fixes the phases in the two formulas.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Collar

open Matrix Finset Mbl.Memory Spectral Rotation Rotation.CoreProblem
open scoped Matrix.Norms.L2Operator

open Mbl.Probability.Front

variable {p q : Base} {Λ Γ : Finset ℤ} {t : ℝ}

def origin (u : ℝ) (ω : Sample) : Base := ⟨u,ω,0⟩

lemma Large.zero_allowed {u : ℝ} (h : Large u) : Allowed u (physical 0) :=
  h.physical_allowed (by rw [norm_zero]; exact (h.zp _).le)

lemma Large.shift_allowed {u : ℝ} (h : Large u) (ht : |t| ≤ (u^128)⁻¹) :
    Allowed u (physical t) := by
  apply h.physical_allowed
  rwa [Complex.norm_real,Real.norm_eq_abs,_root_.zpow_neg,zpow_ofNat]

lemma real_origin : RealPoint (physical 0) := by
  simpa only [Complex.ofReal_zero] using real_physical 0

lemma bare_origin (p : Base) (Λ : Finset ℤ) : p.bare Λ (physical 0) = fieldOp Λ p.ω := by
  simp [Base.bare,physical]

structure Coincide (p q : Base) (t : ℝ) (Λ : Finset ℤ) : Prop where
  first : Valid p Λ
  second : Valid q Λ
  same : p.u = q.u
  radius : |t| ≤ (p.u^128)⁻¹
  field : ∀ i ∈ Λ, (p.ω + t • p.v) i = q.ω i

namespace Coincide

variable (h : Coincide p q t Λ)
include h

lemma subset (k : Γ ⊆ Λ) : Coincide p q t Γ :=
  ⟨h.first.subset k,h.second.subset k,h.same,h.radius,fun i hi => h.field i (k hi)⟩

lemma bare : p.bare Λ (physical t) = q.bare Λ (physical 0) := by
  rw [bare_origin,Base.bare,show (physical t).z = (t:ℂ) from rfl,← field_linear]
  unfold fieldOp
  congr 1
  funext s
  unfold energy
  exact sum_congr rfl fun i _ => by rw [h.field i i.property]

lemma model : p.model Λ (physical t) = q.model Λ (physical 0) := by
  rw [Base.model_eq,Base.model_eq,h.bare]
  simp only [Base.exchangePart,Base.coeff,h.same,physical]

lemma forward : p.forward Λ (physical t) = q.forward Λ (physical 0) := by
  have hs := h.second.small h.second.toLarge.zero_allowed
  have hg := h.second.gaps
  rw [← h.same] at hs hg
  exact columns_agree (h.first.small (h.first.toLarge.shift_allowed h.radius))
    h.first.gaps hs hg (real_origin.model q Λ) h.model

lemma backward : p.backward Λ (physical t) = q.backward Λ (physical 0) := by
  rw [h.first.backward_star (h.first.toLarge.shift_allowed h.radius) (real_physical t),
    h.second.backward_star h.second.toLarge.zero_allowed real_origin,h.forward]

lemma correction : p.correction Λ (physical t) = q.correction Λ (physical 0) := by
  rw [Base.correction,Base.correction,h.backward,h.model,h.forward,h.bare]

lemma boundary (k : Λ ⊆ Γ) (i : ℤ) :
    p.boundary k i (physical t) = q.boundary k i (physical 0) := by
  rw [Base.boundary,Base.boundary,h.backward,h.forward]
  simp only [Base.coeff,h.same,physical]

end Coincide

end Mbl.Heisenberg.Collar
