import Kpz.ThermalCells.CellSlide

/-!
# The slide identity on two cells without the probe

The same boundary operator occurs at both ends, with the outgoing
one conjugated by a single sweep. The identity is linear in the flow
coefficients.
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

open Kpz.ThermalHierarchy

variable [NeZero m]

def cellEnd (Q : RationalSquare V) (K : ℝ → PairM α (Fin d))
    (m : ℕ) [NeZero m] (n : ℕ) :=
  iteratedDeriv n (Probe.endpoint Q m (source K)) 0

def endCorrection (Q : RationalSquare V) (K : ℝ → PairM α (Fin d))
    (m : ℕ) [NeZero m] (c : Flows) :=
  ∑ n ∈ c.support, c n • (Complex.I • cellEnd Q K m n)

lemma boundary_coefficient (h : Intertwines Q R K) (p : Fin L) (n : ℕ) :
    iteratedDeriv n (boundary Q K m p) 0 = eA2 (Fin d) (inCell p (cellEnd Q K m n)) := by
  let A := (eA2 (Fin d) (α := α) (d := d) (r := m*L)).comp
    (inCell (m := m) p)
  exact iterated_linear (A.toLinearMap.restrictScalars ℝ)
    (Probe.smooth_endpoint Q (smooth_source h.smooth)) n 0

lemma bulk_derivative :
    iteratedDeriv n (bulk α Q m n) 0 =
      siteHom _ _ (iteratedDeriv n (bulkTerms Q m n) 0) :=
  iterated_linear ((siteHom _ _).toLinearMap.restrictScalars ℝ) (smooth_bulkTerms Q) n 0

def cellSweep (R : Gate α d) (m : ℕ) (p : Fin L) :=
  inCell p (R.Ug (r := m))

variable [NeZero d]

theorem Intertwines.project (h : Intertwines Q R K) (hn : n+2 ≤ m) :
    let S := cellSweep (L := 2) R m
    let H := siteHom α _ (iteratedDeriv n (bulkTerms Q m n) 0)
    let B := cellEnd Q K m n
    Ad (S 1 * S 0) (H + inCell 0 B) = Ad (S 1) (inCell 1 B) + H := by
  intro S H B
  apply Probe.first_injective (β := Fin d)
  simp only [Ad,map_add,map_mul,eA2_conjTranspose,H,eA2_site]
  have he := h.coefficient hn
  rw [bulk_derivative,boundary_coefficient h,boundary_coefficient h] at he
  simp only [Ad] at he
  exact he

theorem Intertwines.flow {c : Flows} (h : Intertwines Q R K) (hc : width c ≤ m) :
    let S := cellSweep (L := 2) R m
    let H := siteHom α _ (∑ i : Fin m, Q.flowDensity (index m 2 (0,i)) c)
    let B := endCorrection Q K m c
    Ad (S 1 * S 0) (H + inCell 0 B) = Ad (S 1) (inCell 1 B) + H := by
  dsimp only
  rw [← cell_coefficient]
  unfold endCorrection
  simp only [← Complex.coe_smul,map_sum,map_smul,← Finset.sum_add_distrib,Ad,
    Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul,← smul_add]
  refine sum_congr rfl fun i hi => ?_
  have hh := h.project (width_le.mp hc i hi)
  simp only [Ad] at hh
  rw [hh]

end Displacement
end Kpz.Yangian.Cells
