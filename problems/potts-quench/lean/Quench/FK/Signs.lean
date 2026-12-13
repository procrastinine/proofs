module

public import Quench.FK.Probe

/-!
# A common sign for connected correlations at two cuts

The unnormalized connected trace of two oriented probes is a
nonnegative multiple of the determinant for two FK identifications.
The result applies to every finite graph representing the two traces,
including graphs with an initial boundary partition.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK

open Matrix Potts

variable {J C V E X : Type*}

section

variable [Fintype X] [DecidableEq X]

def bracket (L R A B : Matrix X X ℝ) := trace (L * A * R * B)

def fluctuation (L R A B : Matrix X X ℝ) :=
  bracket L R A B * bracket L R 1 1 - bracket L R A 1 * bracket L R 1 B

def covariance (L R A B : Matrix X X ℝ) := fluctuation L R A B / (trace (L * R))^2

theorem covariance_eq (L R A B : Matrix X X ℝ) :
    covariance L R A B = bracket L R A B / trace (L * R) -
      (bracket L R A 1 / trace (L * R)) * (bracket L R 1 B / trace (L * R)) := by
  rw [covariance, fluctuation, show bracket L R 1 1 = trace (L * R) by simp [bracket]]
  by_cases h : trace (L * R) = 0
  · simp [h]
  · field_simp

end

variable [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
  [Fintype C] [DecidableEq C]

/-- A spin path expansion with two cuts and arbitrary matrix insertions. -/
def Represents (L R : Matrix (J → C) (J → C) ℝ) (P : Model V E)
    (r : Setoid V) (T : Finset E) (p z : J → V × V) (d : ℝ) : Prop :=
  ∀ A B, bracket L R A B = d * P.spinTotal r T (fun c => cutValue p A c * cutValue z B c)

namespace Represents

variable {L R : Matrix (J → C) (J → C) ℝ} {P : Model V E}
  {r : Setoid V} {T : Finset E} {p z : J → V × V} {d : ℝ}

theorem formula (h : Represents L R P r T p z d) (hq : P.q = q C) (F G : Probe J) :
    fluctuation L R (F.matrix C) (G.matrix C) =
      d^2 * (F.unitCoeff.det (F.valueCoeff C) * G.unitCoeff.det (G.valueCoeff C) *
        P.determinant (r ⊔ (F.base p ⊔ G.base z)) T (F.pair p) (G.pair z)) := by
  rw [fluctuation, h, h, h, h, P.cut_pair _ _ hq (F.value _) (G.value _),
    P.cut_pair _ _ hq (F.identity _) (G.identity _),
    P.cut_pair _ _ hq (F.value _) (G.identity _),
    P.cut_pair _ _ hq (F.identity _) (G.value _)]
  dsimp only
  rw [mul_mul_mul_comm d _ d, mul_mul_mul_comm d _ d, ← mul_sub, ← sq, Coeff.determinant]
  rfl

theorem nonneg [Nonempty C] (h : Represents L R P r T p z d) (hq : P.q = q C)
    (F G : Probe J) : 0 ≤ fluctuation L R (F.matrix C) (G.matrix C) := by
  rw [h.formula hq]
  exact mul_nonneg (sq_nonneg _) (mul_nonneg
    (mul_nonneg (F.positive (C := C)).le (G.positive (C := C)).le)
    (P.determinant_nonneg _ _ _ _))

end Represents

end Quench.FK
