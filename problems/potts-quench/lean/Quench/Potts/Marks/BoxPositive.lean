module

public import Quench.FK.Positive
public import Quench.Potts.Torus.SquareRandomCluster
public import Quench.Potts.Torus.BoxMean

/-!
# Positive correlations after translation of a square mark

The colouring of all vertices of the square graph restricts by an
additive map to a translated patch of even vertices. This transfers
the character inequalities through the elimination of the odd spins.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.SpinTorus.BoxMark

open FK (PositiveFourier)
variable {C : Type*} [Fintype C] [DecidableEq C] [AddCommGroup C]
  {j n m : ℕ} [NeZero n] [NeZero m] {l : ℝ} {P : Bulk l} (Y : BoxMark C j)

local notation "w₀" => weight (scale P) (bond l)
local notation "Z" => unmarked C (scale P) (bond l)

omit [Fintype C] [DecidableEq C] in
def placement (i : Fin m) (p : Fin n) : (Vertex m n → C) →+ ArrayAt C j j where
  toFun s k a := s (even (i+Fin.ofNat m k.val) (p+Fin.ofNat n a.val))
  map_zero' := rfl
  map_add' _ _ := rfl

variable (D : Calibrated C P)
include D

theorem lift_sum (F : ArrayAt C n m → ℝ) :
    (∑ x, w₀ x * F x) = Z n m * ((grid m n).model C).spinMean ⊥ univ (fun s => F (fun i p => s (even i p))) := by
  rw [sum_grid _ (bond_dual D) (bond_pos D.ang D.acute),
    trace_grid _ _ (bond_dual D) (bond_pos D.ang D.acute),
    FK.Model.spin_total_free _ _ rfl,mul_assoc]

theorem mean_grid (i : Fin m) (p : Fin n) :
    Y.mean P n m = ((grid m n).model C).spinMean ⊥ univ (fun s => Y.read (placement i p s)) := by
  apply mul_left_cancel₀ (partition_pos D n m).ne'
  rw [mul_comm _ (Y.mean _ _ _),Y.mean_mul D,← Y.first_site P i p,lift_sum D]
  rfl

theorem pair_grid (i : Fin m) (p : Fin n) :
    Y.pair P i p = Z n m * ((grid m n).model C).spinMean ⊥ univ
      (fun s => Y.read (placement 0 0 s) * Y.read (placement i p s)) := by
  simp only [pair,mul_assoc]
  exact lift_sum D (fun z => Y.atSite 0 0 z * Y.atSite i p z)

theorem mean_nonneg (h : PositiveFourier Y.read) :
    0 ≤ Y.mean P n m := by
  rw [Y.mean_grid D 0 0]
  exact ((grid m n).model C).fourier_nonneg _ _ rfl (h.pull _)

theorem covariance_nonneg (h : PositiveFourier Y.read) (i : Fin m) (p : Fin n) :
    0 ≤ (Y.center (Y.mean P n m)).pair P i p := by
  have he := ((grid m n).model C).fourier_covariance ⊥ univ rfl
    (h.pull (placement (0:Fin m) (0:Fin n))) (h.pull (placement i p))
  rw [FK.Model.spinCov,← Y.mean_grid D,← Y.mean_grid D] at he
  rw [pair_center,Y.pair_grid D,← Y.mean_mul D]
  exact le_trans (mul_nonneg (partition_pos D n m).le he) (le_of_eq (by ring))

end Quench.Potts.SpinTorus.BoxMark
