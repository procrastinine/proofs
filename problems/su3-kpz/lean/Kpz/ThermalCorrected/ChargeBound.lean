import Kpz.ThermalCorrected.CurrentRMS
import Kpz.ThermalCurrent.VertexNorm

/-!
# A residual register at the incoming end

If only some registers are transported through a chain, the
outgoing charge still contains the spins of the unused registers.
The two end terms then play different roles. One conserves the
unused spin plus the physical spin, and the other acts only near
the far end and commutes with the unused spin.
-/

noncomputable section

open Matrix MeasureTheory Filter Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Singlet Kpz.Rows Kpz.Yangian Kpz.ThermalState Kpz.ThermalTransport.Auxiliary
open scoped Topology InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.FiniteRow

variable {d n N r : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {η : Bond d} {B β t v C ρ : ℝ}

open Kpz.ThermalCurrent Kpz.Yangian.Corrected.Window Weighted

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {q : One d}
    {H J : M ι} {a m : ℕ} {ε : ℝ}

variable {X Y : Joint α d (edges n+1)} {w : ℕ} {i : ℕ → Fin (edges n)}
    {T : M α}

omit [Nonempty α] in
/-- Compatibility of the remaining two ends is a local spin test. -/
theorem compatible.of_ends (hi : CentralBlock i N r) (hw : w ≤ r)
    (hx : InBall (endSite false (edges n)) w X)
    (hy : InBall (endSite true (edges n)) w Y)
    (hs : Commute X (auxHom α _ T + siteHom α _ (∑ j : Fin (edges n+1), loc j q)))
    (ht : Commute Y (auxHom α _ T)) :
    compatible (X+Y) q T i N := by
  intro a ha
  have hu := hi.inside a ha
  unfold Inside at hu
  have hx' : compatible X q T i N := by
    apply compatible.incoming hs
    intro b hb j hj
    have hi' := hi.inside b hb
    unfold Inside at hi'
    exact Kpz.LaxFamily.SU_comm_siteHom (hx j (by simp [offset,endSite];omega)) _
  refine (hx' _ ha).add_left ?_
  rw [partialSpin,leftWave_eq,Kpz.Yangian.left,map_sum]
  refine ht.add_right (Commute.sum_right _ _ _ fun j hj => ?_)
  rw [mem_Iio,Fin.lt_def,Fin.val_succ] at hj
  exact Kpz.LaxFamily.SU_comm_siteHom (hy j (by
    unfold edges at *
    simp [offset,endSite]
    omega)) _

omit [Nonempty α] in
theorem charge_bound (q : One d) (hT : ‖T‖ ≤ C*N) (hs : edges n+1 ≤ 8*N)
    (i : ℕ → Fin (edges n)) (k : ℝ) :
    ‖chargeWave q T i N k‖ ≤ (C+8*‖q‖)*(N:ℝ)^2 := by
  have hn : (↑(edges n+1) : ℝ) ≤ 8*N := by exact_mod_cast hs
  rw [chargeWave,plane]
  refine (norm_sum_le_of_le _ (n:=fun _ => C*N+‖q‖*(8*(N:ℝ))) ?_).trans_eq
    (by simp; ring)
  intro a _
  rw [norm_smul,norm_ph,one_mul,partialSpin,leftWave_eq,Kpz.Yangian.left]
  exact (norm_add_le _ _).trans (add_le_add ((norm_register _).trans hT)
    (((norm_siteHom _ _).trans (Kpz.ThermalState.Block.norm_loc_sum _ _)).trans
      (mul_le_mul_of_nonneg_left hn (norm_nonneg _))))

end Kpz.ThermalTransport.FiniteRow

