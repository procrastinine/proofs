import Kpz.ThermalVertex.Return
import Kpz.ThermalCurrent.VertexGradeLabels

/-!
# A single-site contraction uniform in the register

For every rational zero-rapidity gate, the physical spin is
contracted by a fixed factor as soon as the normalized spin
variance of the register is at least that of the site.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalVertex

variable {N d : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {A : Rep G α} {V : Rep G (Fin d)} {R : Gate α d}


def margin (V : Rep G (Fin d)) :=
  min (1/2) (min (G.Cadj/2) V.cT / (1 + N * Turn.cost V ^ 2))

theorem margin_pos (hv : 0 < V.cT) : 0 < margin V := by
  have := G.Cadj_pos
  unfold margin
  positivity

theorem margin_half (V : Rep G (Fin d)) : margin V ≤ 1/2 := min_le_left _ _

private theorem margin_le {x r : ℝ} (hr : 0 < r)
    (hl : min (G.Cadj/2) V.cT ≤ r) (h : r ≤ N * Turn.cost V ^ 2 * x) :
    margin V ≤ x := by
  have hn : 0 ≤ (N:ℝ) * Turn.cost V ^ 2 := by positivity
  have hx : 0 ≤ x := nonneg_of_mul_nonneg_right (hr.le.trans h) (by
    exact lt_of_le_of_ne hn fun he => by rw [← he,zero_mul] at h; linarith)
  refine (min_le_right _ _).trans ((div_le_iff₀ (by positivity : 0 < 1 + N * Turn.cost V^2)).mpr ?_)
  exact hl.trans (h.trans (by rw [mul_comm x,add_mul,one_mul]; linarith))

variable [NeZero d] [Nonempty α]

theorem Mode.strict {a : ℝ} (h : Mode V R a) (hR : GateAt A V 0 R.R)
    (hv : 0 < V.cT) (ha : V.cT ≤ A.cT) (b : Fin N) : |1-a| ≤ 1 - margin V := by
  have hp := hv.trans_le ha
  have hM := Sparse.pair_norm A V
  have hl := (h.bounds hv hR b hM).2
  have hu := h.return_bound (defect_total hR) hv ha b hM
  have hm : (Real.sqrt ((N:ℝ) * A.cT) * Turn.cost V)^2 =
      (N:ℝ) * Turn.cost V ^ 2 * A.cT := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    ring
  rw [hm] at hl hu
  have hlo : margin V ≤ a := by
    refine margin_le (half_pos G.Cadj_pos) (min_le_left ..) ?_
    apply le_of_mul_le_mul_right _ hp
    linarith only [hl]
  have hhi : margin V ≤ 2-a := by
    refine margin_le hv (min_le_right ..) ?_
    apply le_of_mul_le_mul_right _ hp
    linarith only [hu]
  rw [abs_le]
  constructor <;> linarith only [hlo,hhi]

theorem strict (hV : SingleSpin V) (hv : 0 < V.cT) (ha : V.cT ≤ A.cT)
    (hR : GateAt A V 0 R.R) (b : Fin N) :
    ∃ a : ℝ, Mode V R a ∧ |1-a| ≤ 1 - margin V := by
  obtain ⟨a,ha'⟩ := exists_mode (defect_total hR) hV hv b
  exact ⟨a,ha',ha'.strict hR hv ha b⟩

end Kpz.ThermalVertex
