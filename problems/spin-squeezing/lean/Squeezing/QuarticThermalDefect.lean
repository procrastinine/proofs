module

public import Squeezing.QuarticThermalCurved

@[expose] public section

/-!
# Curvature from two-body operators

Both the deficit in total spin and the energy of antiferromagnetic
exchange vanish on parallel products. Adding their nonnegative
contributions gives a curvature operator for a Hamiltonian containing
at most four-spin interactions.
-/

noncomputable section
namespace Squeezing.QuarticThermal

open ChainOperators HybridCasimir HybridQuench
open scoped InnerProductSpace

variable {N : ℕ} {Edge : Type*} [Fintype Edge]

def defect (l r : Edge → Fin N) (J : Edge → ℝ) : Op N :=
  ((1/(N:ℝ)^2:ℝ):ℂ) • ((((N:ℝ)*(N+2)/4:ℝ):ℂ) • (1 : Op N) - casimir N) -
    ((1/(N:ℝ):ℝ):ℂ) • HybridQuench.exchange l r J

def soft (l r : Edge → Fin N) (J : Edge → ℝ) : Op N :=
  curved (base l r J) (defect l r J)

theorem rotational_one (N : ℕ) : Rotational (1 : Op N) :=
  ⟨fun _ _ => rfl,Commute.one_left _,Commute.one_left _,Commute.one_left _⟩

theorem rotational_sub {K L : Op N} (hK : Rotational K) (hL : Rotational L) :
    Rotational (K - L) := by
  refine ⟨?_,hK.x.sub_left hL.x,hK.y.sub_left hL.y,hK.z.sub_left hL.z⟩
  intro u v
  change ⟪K u-L u,v⟫_ℂ = ⟪u,K v-L v⟫_ℂ
  rw [inner_sub_left,inner_sub_right]
  exact congrArg₂ (·-·) (hK.symmetric u v) (hL.symmetric u v)

theorem defect_rotational (l r : Edge → Fin N) (J : Edge → ℝ) :
    Rotational (defect l r J) :=
  rotational_sub ((rotational_sub ((rotational_one N).scalar _) (Rotational.total_spin N)).scalar _)
    ((Rotational.exchange l r J).scalar _)

theorem base_defect (l r : Edge → Fin N) (J : Edge → ℝ) :
    Commute (base l r J) (defect l r J) := by
  have h := Rotational.exchange l r J
  have hc : Commute (HybridQuench.exchange l r J) (casimir N) :=
    ((h.x.pow_right 2).add_right (h.y.pow_right 2)).add_right (h.z.pow_right 2)
  have hk : Commute (base l r J) (casimir N) :=
    hc.add_left (commute_scalar (Commute.refl _) _)
  have he : Commute (base l r J) (HybridQuench.exchange l r J) :=
    (Commute.refl _).add_left (commute_scalar hc.symm _)
  exact (commute_scalar ((commute_scalar (Commute.one_left _) _).sub_left hk.symm) _).symm.sub_right
    (commute_scalar he.symm _).symm

theorem soft_symmetric (l r : Edge → Fin N) (J : Edge → ℝ) :
    (soft l r J).toLinearMap.IsSymmetric :=
  curved_symmetric (base_rotational _ _ _) (defect_rotational _ _ _)

theorem soft_conserved (l r : Edge → Fin N) (J : Edge → ℝ) :
    Commute (soft l r J) (jz N) :=
  curved_conserved (base_rotational _ _ _) (defect_rotational _ _ _)

end Squeezing.QuarticThermal
