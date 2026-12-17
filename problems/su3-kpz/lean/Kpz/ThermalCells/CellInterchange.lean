import Kpz.ThermalCells.PlaceWalk

/-!
# The Yang--Baxter relation on a cell

Only the dependence of the crossing of the two registers on the probe
rapidity needs to be smooth. The moving gate can be fixed throughout.
-/

noncomputable section

open Fin.NatCast
open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.Cells

open Periodic

namespace Displacement

variable {α : Type} [Fintype α] [DecidableEq α]
variable {N d L m n r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {Q : RationalSquare V}

    {R : Gate α d} {K : ℝ → PairM α (Fin d)}

structure Intertwines (Q : RationalSquare V) (R : Gate α d)
    (K : ℝ → PairM α (Fin d)) : Prop where
  smooth : Smooth K
  unitary : ∀ z, (K z)ᴴ * K z = 1
  braid : ∀ z, emb12 (K z) * emb13 R.R * emb23 (Q.R z) =
    emb23 (Q.R z) * emb13 R.R * emb12 (K z)

abbrev System (α : Type) (d m L : ℕ) := (α × Fin d) × Cfg d (m*L)

def sweep (R : Gate α d) (m : ℕ) (p : Fin L) : Mat (System α d m L) :=
  eA2 (Fin d) (inCell p (R.Ug (r := m)))

def auxiliary (K : ℝ → PairM α (Fin d)) (m L : ℕ) (z : ℝ) : Mat (System α d m L) :=
  auxHom _ _ (K z)

lemma sweep_unit (R : Gate α d) (m : ℕ) (p : Fin L) :
    sweep R m p * (sweep R m p)ᴴ = 1 := by
  rw [sweep,← eA2_conjTranspose,← inCell_star,← map_mul,← map_mul,
    R.Ug_unitary.2,map_one,map_one]

lemma Intertwines.aux_unit (h : Intertwines Q R K) (m L : ℕ) (z : ℝ) :
    (auxiliary K m L z)ᴴ * auxiliary K m L z = 1 := by
  rw [auxiliary,conjTranspose_auxHom,← map_mul,h.unitary,map_one]

lemma Intertwines.aux_smooth (h : Intertwines Q R K) (m L : ℕ) :
    Smooth (auxiliary K m L) :=
  smooth_linear ((auxHom _ _).toLinearMap.restrictScalars ℝ) h.smooth

variable [NeZero m]

def probe (α : Type) [Fintype α] [DecidableEq α]
    (Q : RationalSquare V) (m : ℕ) [NeZero m] (p : Fin L) (z : ℝ) : Mat (System α d m L) :=
  eB2 α (inCell p (walk Q (0 : Fin m) m z))

variable [NeZero d]

lemma probe_unit (p : Fin L) (z : ℝ) :
    probe α Q m p z * (probe α Q m p z)ᴴ = 1 := by
  rw [probe,← eB2_conjTranspose,← inCell_star,← map_mul,← map_mul,
    walk_unit,map_one,map_one]

omit [NeZero d] in
lemma probe_smooth (p : Fin L) : Smooth (probe α Q m p) :=
  smooth_linear ((eB2 α).toLinearMap.restrictScalars ℝ)
    (smooth_linear ((inCell p).toLinearMap.restrictScalars ℝ) (walk_smooth Q _ _))

omit [NeZero d] in
theorem Intertwines.cell [NeZero L] (h : Intertwines Q R K) (p : Fin L) (z : ℝ) :
    auxiliary K m L z * sweep R m p * probe α Q m p z =
    probe α Q m p z * sweep R m p * auxiliary K m L z := by
  have he := (interchange (K z) (fun _ => R.R) (fun _ => Q.R z)
    (segment_nodup (base m p) (Nat.le_mul_of_pos_right m (NeZero.pos L)))
    (fun _ _ => h.braid z)).eq
  rw [auxiliary,sweep,probe,inCell_walk,walk,← homogeneous,inCell_row,Matrix.mul_assoc]
  exact he

omit [NeZero d] in
lemma far {p q : Fin L} (hp : p ≠ q) (z : ℝ) :
    Commute (sweep R m p) (probe α Q m q z) :=
  disjoint_cells hp _ _

lemma far_velocity {p q : Fin L} (hp : p ≠ q) (z : ℝ) :
    Commute (sweep R m p) (velocity (probe α Q m q) z) := by
  have h := commute_iterated (probe_smooth (Q := Q) (α := α) (m := m) q)
    (fun t => far (R := R) hp t) 1 z
  rw [iteratedDeriv_one] at h
  exact h.mul_right (Probe.commute_adjoint (far hp z) (probe_unit q z))

theorem Intertwines.local_slide [NeZero L] (h : Intertwines Q R K) (p : Fin L) (z : ℝ) :
    Ad (sweep R m p) (velocity (probe α Q m p) z +
      Ad (probe α Q m p z) (source (auxiliary K m L) z)) =
      source (auxiliary K m L) z + Ad (auxiliary K m L z)ᴴ (velocity (probe α Q m p) z) :=
  differentiated (sweep_unit ..) (h.aux_unit m L) (fun t => mul_eq_one_comm.mp (probe_unit p t))
    (h.aux_smooth m L) (probe_smooth p) (h.cell p) z

end Displacement
end Kpz.Yangian.Cells
