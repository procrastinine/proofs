module

public import Mbl.Heisenberg.Preparation.Comparison
public import Mbl.Heisenberg.Preparation.Grid

/-!
# A reference point with separated energies and velocities
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Mbl.Memory Mbl.Intervals Mbl.Probability.Front MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Rotation

open Spectral Metric Filter
open scoped Topology

namespace CoreProblem

open Matrix hiding zpow_neg

variable {u : ℝ} {r : ℕ} {I M J : Finset ℤ} {x y v : Sample}
    (P : CoreProblem u I M J) (h : Size u r J)

abbrev ScaledFrame (y : Sample) := Frame (P.scaled y)

def frame (hy : y ∈ P.domain) : P.ScaledFrame y :=
  (Frame.ofHermitian (P.matrix_hermitian hy)).rescale (scale u)

include h

lemma line_radius {t : ℝ} (ht : |t| ≤ 1) : |t| ≤ u^(100:ℤ) :=
  ht.trans ((zpow_zero u).ge.trans (h.zle (by decide)))

lemma scaled_close (hy : y ∈ P.domain) :
    ‖P.scaled y - realDiag (classicalLevels u I y)‖ ≤ u^(-900:ℤ) := by
  rw [scaled_base,scaled,← smul_sub,matrix,fieldOp,add_sub_cancel_left,scaled_norm h]
  exact h.mult (norm_nonneg _) le_rfl (P.V_norm h hy) (by decide)

lemma probe_close (hx : x ∈ P.active) (hv : Unit J v)
    (hy : ∀ z ∈ J, |y z - x z| ≤ u^(-300:ℤ)) :
    ‖P.probe r v y - realDiag (classicalLevels u I v)‖ ≤ u^(-730:ℤ) := by
  rw [probe,scaled_base,← smul_sub,scaled_norm h]
  exact h.mult (norm_nonneg _) le_rfl (P.velocity_close h hx hy hv) (by decide)

lemma anchor_slope (hx : x ∈ P.active) (hv : Unit J v) {t : ℝ} (ht : |t| ≤ 1)
    (f : P.ScaledFrame (line u x v t)) {i j : Config I}
    (hp : ‖f.projection {j}-select {i}‖ ≤ u^(-30:ℤ)) :
    ‖f.slope (P.probe r v (line u x v t)) j - (classicalLevels u I v i:ℂ)‖ ≤ u^(-20:ℤ) := by
  have hm := P.probe_norm h hx hv (line_radius h ht)
  have hb := P.probe_close h hx hv (near_line h _ hv (line_radius h ht))
  refine (f.slope_near hp).trans (h.add_le ?_ hb (by decide : (-29:ℤ) < -20) (by decide))
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right
    (h.zpos _).le (show ‖P.probe r v (line u x v t)‖ ≤ 1 by linarith))
    (by unfold dim; positivity)).trans (h.raise (h.dim_le P.left_subset) (by decide))

lemma stable_gap {a b c d : ℝ} {i j : ℤ} (hij : i < j)
    (hac : |a-c| ≤ u^i) (hbd : |b-d| ≤ u^i) (hab : u^j ≤ |a-b|) :
    u^i ≤ |c-d| := by
  have ht := h.raise (by linarith [h.big] : 3 ≤ u) hij
  linarith [abs_sub_le a c b,abs_sub_le c d b,abs_sub_comm d b]

lemma stable_slope {a b : ℝ} {c d : ℂ}
    (hac : ‖c-(a:ℂ)‖ ≤ u^(-20:ℤ)) (hbd : ‖d-(b:ℂ)‖ ≤ u^(-20:ℤ))
    (hab : u^(-8:ℤ) ≤ |a-b|) : u^(-20:ℤ) ≤ ‖c-d‖ := by
  have ht := h.raise (by linarith [h.big] : 3 ≤ u) (by decide : (-20:ℤ) < -8)
  have hh := dist_triangle (a:ℂ) c (b:ℂ)
  have hh' := dist_triangle c d (b:ℂ)
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,norm_sub_rev _ c,← Complex.ofReal_sub,
    complex_norm_real] at hh
  simp only [dist_eq_norm] at hh'
  linarith

lemma anchor (hx : x ∈ P.active) (hv : Direction u I J v) :
    ∃ t : ℝ, |t| ≤ 1 ∧ ∃ f : P.ScaledFrame (line u x v t),
      ∀ i j, i ≠ j → u^(-1000:ℤ) ≤ |f.E i-f.E j| ∧
        u^(-1000:ℤ) ≤ ‖f.slope (P.probe r v (line u x v t)) i -
          f.slope (P.probe r v (line u x v t)) j‖ := by
  obtain ⟨t,ht,hg⟩ := P.anchor_point h x hv
  have hy := P.line_mem h hx hv.1 (line_radius h ht)
  let f := P.frame hy
  refine ⟨t,ht,f,fun i j hij => ?_⟩
  have hh := h.small (h.dim_le P.left_subset) (P.scaled_close h hy)
    (by decide : (-900:ℤ)+2 ≤ -630 + -30) (by decide)
  obtain ⟨k,l,hkl,hk,hl,hp,hq⟩ := hh.distinct f
    (fun k l hkl => (h.zle (by decide)).trans (hg k l hkl)) hij
  constructor
  · refine (h.zle (by decide : (-1000:ℤ) ≤ -630)).trans
      (stable_gap h (by decide : (-630:ℤ) < -620)
        (hk.le.trans (half_le_self (h.zpos _).le)) (hl.le.trans (half_le_self (h.zpos _).le))
        (hg k l hkl))
  exact (h.zle (by decide : (-1000:ℤ) ≤ -20)).trans
    (stable_slope h (P.anchor_slope h hx hv.1 ht f hp)
      (P.anchor_slope h hx hv.1 ht f hq) (direction_gap h hv hkl))

end CoreProblem

end Rotation

end Mbl.Heisenberg
