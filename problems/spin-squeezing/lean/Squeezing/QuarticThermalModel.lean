module

public import Squeezing.Rotational

@[expose] public section

/-!
# A rotationally invariant magnet with an adjustable axial curvature

Subtracting the collective Casimir from the exchange energy favors a
large spin. The axial potential controls the cost of distributing that
spin over charge sectors, independently of the exchange graph.
-/

noncomputable section
namespace Squeezing.QuarticThermal

open ChainOperators Exchange HybridCasimir HybridQuench Axial
open scoped InnerProductSpace

variable {N : ℕ} {Edge : Type*} [Fintype Edge]

def base (l r : Edge → Fin N) (J : Edge → ℝ) : Op N :=
  HybridQuench.exchange l r J + ((-1/(N:ℝ):ℝ):ℂ) • casimir N

def potential (N : ℕ) (b m : ℝ) : ℝ := b*m^2/N + m^4/(N:ℝ)^3

def magnet (l r : Edge → Fin N) (J : Edge → ℝ) (b : ℝ) : Op N :=
  base l r J + profile N (potential N b)

theorem base_rotational (l r : Edge → Fin N) (J : Edge → ℝ) : Rotational (base l r J) :=
  (Rotational.exchange l r J).add ((Rotational.total_spin N).scalar _)

theorem symmetric (l r : Edge → Fin N) (J : Edge → ℝ) (b : ℝ) :
    (magnet l r J b).toLinearMap.IsSymmetric := by
  intro u v
  let A := profile N (potential N b)
  change ⟪base l r J u + A u,v⟫_ℂ = ⟪u,base l r J v + A v⟫_ℂ
  rw [inner_add_left,inner_add_right]
  exact congrArg₂ (·+·) ((base_rotational l r J).symmetric u v)
    (profile_symmetric N (potential N b) u v)

theorem conserved (l r : Edge → Fin N) (J : Edge → ℝ) (b : ℝ) :
    Commute (magnet l r J b) (jz N) :=
  (base_rotational l r J).z.add_left (profile_charge _ _)

theorem zero_curvature (N : ℕ) :
    potential N 0 = (fun m => m^4/(N:ℝ)^3) := by funext m; simp [potential]

theorem potential_confining (N : ℕ) (b : ℝ) :
    Confining (potential N b) (b/N) := by
  have h := (Confining.quadratic (b/N)).add
    (Confining.quartic (by positivity : 0 ≤ 1/(N:ℝ)^3))
  simpa only [add_zero,div_mul_eq_mul_div,one_mul] using! h

theorem potential_outward (N : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    Confining (potential N b) 0 := by
  intro m
  have h := potential_confining N b m
  have hg : 0 ≤ b/(N:ℝ) * (2*m+1)^2 := by positivity
  linarith

end Squeezing.QuarticThermal
