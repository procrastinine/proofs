module

public import Squeezing.QuarticThermalShiftEnergy

@[expose] public section

/-!
# A continuously variable reduction of the quadratic cost

A rotationally invariant operator $0\le U\le 1$ can reduce the curvature
from one to $1-U$. Adding $U/4$ keeps the parallel product energy
unchanged whenever that product has $U=1$.
-/

noncomputable section
namespace Squeezing.QuarticThermal

open ChainOperators HybridCasimir HybridQuench HybridGibbs Conjecture Axial GuardHilbert
open scoped InnerProductSpace

variable {N : ℕ} {K U : Op N}

def adjusted (K U : Op N) :=
  curved K (1 - U) + ((1/4:ℝ):ℂ) • U

/-- The active state and the symmetric equilibrium need not sample the
same eigenvalues of the invariant observable $U$. -/
structure Modulation (K U : Op N) : Prop where
  base : Rotational K
  spin : Rotational U
  commute : Commute K U
  interval : ∀ v, ‖v‖ = 1 → expval U v ∈ Set.Icc (0:ℝ) 1
  parallel : U (plusX N) = plusX N

namespace Modulation

variable (h : Modulation K U)
include h

theorem complement : Rotational (1-U) := rotational_sub (rotational_one _) h.spin

theorem conserved : Commute (adjusted K U) (jz N) :=
  (curved_conserved h.base h.complement).add_left (h.spin.scalar _).z

theorem symmetric : (adjusted K U).toLinearMap.IsSymmetric := by
  intro v w
  change ⟪curved K (1-U) v + (((1/4:ℝ):ℂ) • U) v,w⟫_ℂ =
    ⟪v,curved K (1-U) w + (((1/4:ℝ):ℂ) • U) w⟫_ℂ
  rw [inner_add_left,inner_add_right]
  exact congrArg₂ (·+·) (curved_symmetric h.base h.complement v w)
    ((h.spin.scalar (1/4)).symmetric v w)

theorem initial : adjusted K U (plusX N) =
    K (plusX N) + profile N (potential N 0) (plusX N) + ((1/4:ℝ):ℂ) • plusX N := by
  have hl : (1-U) (plusX N) = 0 := by rw [sub_apply,one_apply_eq_self,h.parallel,sub_self]
  rw [adjusted,add_apply,smul_apply,h.parallel,curved,add_apply,add_apply,
    mul_apply_eq_comp,hl,map_zero,add_zero]

theorem delta (v : Space N) (hv : ‖v‖=1) :
    expval (curved K (1-U)) v ≤ expval (adjusted K U) v ∧
      expval (adjusted K U) v ≤ expval (curved K (1-U)) v + 1/4 := by
  rw [adjusted,form_add,CollectiveTraces.expval_rsmul]
  exact ⟨by linarith only [(h.interval v hv).1],by linarith only [(h.interval v hv).2]⟩

theorem range (s : Levels K U) (i : Fin (2^N)) : s.b i ∈ Set.Icc (0:ℝ) 1 := by
  rw [←level_expval _ _ _ (s.B.norm_eq_one i) (s.hb i)]
  exact h.interval _ (s.B.norm_eq_one i)

theorem complement_range {A : Op N} (s : Levels A (1-U)) (i : Fin (2^N)) :
    s.b i ∈ Set.Icc (0:ℝ) 1 := by
  have he : expval (1-U) (s.B i) = 1 - expval U (s.B i) := by
    simp [expval,sub_apply,inner_sub_right,inner_self_eq_norm_sq_to_K,s.B.norm_eq_one]
  rw [←level_expval _ _ _ (s.B.norm_eq_one i) (s.hb i),he]
  have h₁ := h.interval _ (s.B.norm_eq_one i)
  exact ⟨sub_nonneg.mpr h₁.2,sub_le_self _ h₁.1⟩

theorem complement_levels : Nonempty (Levels K (1-U)) :=
  levels h.base h.complement ((Commute.one_right _).sub_right h.commute)

theorem sandwich (v : Space N) :
    expval (K + profile N (potential N 0)) v ≤ expval (curved K (1-U)) v ∧
      expval (curved K (1-U)) v ≤ expval (K + profile N (potential N 1)) v := by
  obtain ⟨s⟩ := h.complement_levels
  exact s.sandwich (h.complement_range s) _

theorem plane (β : ℝ) (hβ : 0 ≤ β) :
    2*gibbs (adjusted K U) ((jz N)^2) β ≤ gibbs (adjusted K U) (planar N) β := by
  let A := K + ((1/4:ℝ):ℂ) • U
  have ha : Rotational A := h.base.add (h.spin.scalar _)
  have hc : Commute A (1-U) := (Commute.one_right _).sub_right
    (h.commute.add_left (commute_scalar (Commute.refl _) _))
  obtain ⟨s⟩ := levels ha h.complement hc
  have he : adjusted K U = curved A (1-U) := by
    unfold adjusted curved A
    abel
  rw [he]
  exact s.plane_bound (fun i => (h.complement_range s i).1) β hβ

end Modulation

namespace Levels

variable (s : Levels K U)

def adjustedEnergy (i : Fin (2^N)) :=
  s.E i + potential N (1-s.b i) (s.m i) + s.b i/4

theorem adjusted_eigen (i : Fin (2^N)) :
    adjusted K U (s.B i) = (s.adjustedEnergy i:ℂ) • s.B i := by
  have hl : (1-U) (s.B i) = ((1-s.b i:ℝ):ℂ) • s.B i := by
    rw [sub_apply,one_apply_eq_self,s.hb,Complex.ofReal_sub,sub_smul,
      Complex.ofReal_one,one_smul]
  have ha : s.adjustedEnergy i = s.E i + potential N 0 (s.m i) +
      (1-s.b i) * (potential N 1 (s.m i) - potential N 0 (s.m i)) + 1/4*s.b i := by
    unfold adjustedEnergy potential
    ring
  rw [adjusted,add_apply,smul_apply,s.hb,curved,add_apply,add_apply,mul_apply_eq_comp,
    s.hE,hl,map_smul,sub_apply,profile_eigen _ (s.hm i),profile_eigen _ (s.hm i),
    ←sub_smul,smul_smul,smul_smul,←add_smul,←add_smul,←add_smul,ha]
  push_cast
  rfl

end Levels

end Squeezing.QuarticThermal
