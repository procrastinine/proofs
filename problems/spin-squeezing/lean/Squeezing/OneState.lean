module

public import Squeezing.ProfileQuench

@[expose] public section

/-!
# Equality of dynamics from the action on one state

If H preserves charge and agrees with F(Q) on a single state, it agrees
there throughout the evolution. The hypothesis is a vector equality at
time zero. No information on the other eigenvectors of H is needed.
-/

noncomputable section
namespace Squeezing
open ChainOperators Conjecture Exchange GuardHilbert Axial
open scoped InnerProductSpace

variable {N : ℕ} {A B H : Op N} {ψ : Space N}

theorem fixes_of_kills (h : A ψ = 0) (t : ℝ) :
    Protection.schrodinger A t ψ = ψ := by
  let C := (ContinuousLinearMap.id ℝ ℝ).smulRight ψ
  let G := Protection.generator A
  have hz : G ψ = 0 := by
    change (-Complex.I) • A ψ = 0
    rw [h,smul_zero]
  have hh : ∀ x, C ((0 : ℝ →L[ℝ] ℝ) x) = G (C x) := by
    intro x
    change C 0 = G (x • ψ)
    rw [map_zero,map_smul,hz,smul_zero]
  have he := Protection.flow_intertwines _ _ _ hh 1 t
  have hc : C 1 = ψ := one_smul ℝ _
  rw [Protection.flow,smul_zero,NormedSpace.exp_zero,one_apply_eq_self,hc] at he
  exact he.symm

/-- Commuting energies need only agree on the prepared vector. -/
theorem same_orbit (hab : Commute A B) (he : A ψ = B ψ) (t : ℝ) :
    Protection.schrodinger A t ψ = Protection.schrodinger B t ψ := by
  have hz : (A-B) ψ = 0 := by rw [sub_apply,he,sub_self]
  have hc : Commute B (A-B) := hab.symm.sub_right (Commute.refl _)
  calc
    _ = Protection.schrodinger (B+(A-B)) t ψ := by rw [add_sub_cancel]
    _ = _ := by rw [FieldRotation.factor _ _ hc,fixes_of_kills hz]

namespace ChargeWave

theorem orbit {F : ℝ → ℝ} (hH : Commute H (jz N))
    (he : H (plusX N) = profile N F (plusX N)) (t : ℝ) :
    Protection.schrodinger H t (plusX N) = state N (wave F t) :=
  (same_orbit (Rotational.commute_profile hH F) he t).trans (evolution N F t)

/-- A constant offset on the initial state has no effect on any
collective first or second moment. -/
theorem moments {F : ℝ → ℝ} (hH : Commute H (jz N)) {e : ℝ}
    (he : H (plusX N) = (e:ℂ) • plusX N + profile N F (plusX N)) (t : ℝ) :
    let ψ := Protection.schrodinger H t (plusX N)
    let φ := state N (wave F t)
    ∀ u v w : ℝ, let B := FieldRotation.spin (N:=N) u v w
      expval B ψ = expval B φ ∧ variance B ψ = variance B φ := by
  let E := (e:ℂ) • (1 : Op N)
  have idrot : Rotational (1 : Op N) :=
    ⟨fun _ _ => rfl,Commute.one_left _,Commute.one_left _,Commute.one_left _⟩
  have hrot := idrot.scalar e
  have hc (A : Op N) : Commute E A := HybridQuench.commute_scalar (Commute.one_left _) _
  have haux : H (plusX N) = (E+profile N F) (plusX N) := he
  have hh := same_orbit ((hc H).symm.add_right (Rotational.commute_profile hH F)) haux t
  dsimp only
  rw [hh,←evolution]
  exact hrot.moments _ (hc _) _ _

theorem initial_test {F : ℝ → ℝ} (hH : Commute H (jz N)) {e : ℝ}
    (he : H (plusX N) = (e:ℂ) • plusX N + profile N F (plusX N)) (t q : ℝ) :
    squeezeWitness (Protection.schrodinger H t (plusX N)) q ↔
      squeezeWitness (state N (wave F t)) q := by
  have h := moments hH he t
  exact ⟨HybridWitness.witness_of_moments (fun u v w =>
    ⟨(h u v w).1.symm,(h u v w).2.symm⟩),HybridWitness.witness_of_moments h⟩

end ChargeWave
end Squeezing
