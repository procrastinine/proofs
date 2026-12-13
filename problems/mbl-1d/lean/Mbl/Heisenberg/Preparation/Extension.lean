module

public import Mbl.Heisenberg.Preparation.Line
public import Mbl.Heisenberg.Preparation.AnalyticTest
public import Mbl.Heisenberg.Thermal.Disk

/-!
# Uniform complex bounds for the two matrices in the test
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

variable {u : ℝ} {r : ℕ} {I M J : Finset ℤ} {x v : Sample}
    (P : CoreProblem u I M J) (h : Size u r J)

def scale (u : ℝ) := u^(-4:ℤ)

def classicalLevels (u : ℝ) (I : Finset ℤ) (x : Sample) :=
  fun s => scale u * energy I 1 x s

def scaled (x : Sample) := (scale u:ℂ) • P.matrix x

def probe (r : ℕ) (v x : Sample) := (scale u:ℂ) • P.velocity r x v

lemma scaled_base (u : ℝ) (I : Finset ℤ) (x : Sample) :
    realDiag (classicalLevels u I x) = (scale u:ℂ) • fieldOp I x := by
  simp only [classicalLevels,realDiag,fieldOp,← Matrix.diagonal_smul, Complex.ofReal_mul]
  rfl

include h

lemma scale_pos : 0 < scale u := h.zpos _

lemma scaled_norm (A : Op I) : ‖(scale u:ℂ) • A‖ = u^(-4:ℤ) * ‖A‖ := by
  rw [norm_smul,complex_norm_real,abs_of_pos (scale_pos h)]
  rfl

lemma base_norm (hx : x ∈ P.active) : ‖realDiag (classicalLevels u I x)‖ ≤ u^(-3:ℤ) := by
  rw [scaled_base,scaled_norm h]
  exact h.mult (norm_nonneg _) le_rfl
    ((P.field_small h (fun z hz => P.fields _ hx z (P.left_subset hz))).trans_eq
      (zpow_one u).symm) (by decide)

lemma control_growth :
    Real.exp (18*u^(-10:ℤ) * Real.log (u^(2*corePower r))) ≤ u := by
  rw [← Real.le_log_iff_exp_le h.pos, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
  rw [← mul_assoc]
  refine mul_le_of_le_one_left (Real.log_nonneg h.one) ?_
  have hh := h.mult (h.zpos _).le (a := (corePower r:ℝ)) (b := u^(-10:ℤ))
    (h.power.trans_eq (zpow_one u).symm) le_rfl (by decide : (1:ℤ) + -10 ≤ -9)
  have ht := (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 36)).trans
    (h.raise (by linarith [h.big]) (by decide : (-9:ℤ) < 0))
  rw [zpow_zero] at ht
  linarith

lemma probe_norm (hx : x ∈ P.active) (hv : Unit J v) {t : ℝ} (ht : |t| ≤ u^(100:ℤ)) :
    ‖P.probe r v (line u x v t)‖ ≤ 1/2 := by
  rw [probe,scaled_norm h]
  refine (h.mult (norm_nonneg _) le_rfl (P.velocity_norm h hx (near_line h _ hv ht) hv)
    (by decide : (-4:ℤ) + 2 ≤ -2)).trans ?_
  have hh := h.raise (by linarith [h.big] : 2 ≤ u) (by decide : (-2:ℤ) < 0)
  rw [zpow_zero] at hh
  linarith

/-- The finite differences are bounded on the real diameter even though
the crude complex estimate loses the inverse of the step. The half-disc
estimate recovers a uniform bound on the smaller disc used for testing. -/
lemma analytic_probe (hx : x ∈ P.active) (hv : Unit J v) :
    ∃ G : ℂ → Op I, DifferentiableOn ℂ G (ball 0 (u^(40:ℤ))) ∧
    (∀ z ∈ ball (0:ℂ) (u^(40:ℤ)), ‖G z‖ ≤ 1) ∧
    ∀ t : ℝ, |t| ≤ 1 → G t = P.probe r v (line u x v t) := by
  obtain ⟨F,hf,hc,he⟩ := P.extend_velocity h hx hv
  have hN : 1 ≤ u^(2*corePower r) := one_le_pow₀ h.one
  have hm : u^(10*(corePower r:ℤ)+2) ≤ u^(2:ℤ) * (u^(2*corePower r))^6 := by
    rw [← pow_mul,← zpow_natCast,← zpow_add₀ h.pos.ne']
    apply h.zle
    omega
  have hh {z : ℂ} (hz : ‖z‖ ≤ u^(100:ℤ)) : z ∈ ball (0:ℂ) (u^(200:ℤ)) := by
    rw [mem_ball,dist_zero_right]
    exact hz.trans_lt (h.zlt (by decide))
  have hreal {t : ℝ} (ht : |t| ≤ 1) : |t| ≤ u^(100:ℤ) :=
    ht.trans ((zpow_zero u).ge.trans (h.zle (by decide)))
  refine ⟨fun z => (scale u:ℂ) • F z,?_,?_,fun t ht => congrArg _ (he t (hreal ht))⟩
  · exact (differentiableOn_const (scale u:ℂ)).smul
      (hf.mono (ball_subset_ball (h.zle (by decide))))
  intro z hz
  rw [scaled_norm h]
  have h₁ : ‖F z‖ ≤ u^(4:ℤ) := by
    refine (norm_le_entries (h.zpos 3).le (fun i j => ?_)).trans
      (h.raise (h.dim_le P.left_subset) (by decide))
    refine (Thermal.Disk.near_center (f := fun w => F w i j) (h.zpos 100) hN
      (h.zpos 2).le ?_ ?_ ?_ (h.zunit (by decide : (-10:ℤ) ≤ 0)) ?_).trans ?_
    · intro w hw
      exact (diff_entry hf i j).differentiableAt (isOpen_ball.mem_nhds (hh hw))
    · exact fun w hw => (entry_le_opNorm _ _ _).trans ((hc w (hh hw)).trans hm)
    · intro t ht
      rw [he t ht]
      exact (entry_le_opNorm _ _ _).trans (P.velocity_norm h hx (near_line h _ hv ht) hv)
    · rw [← zpow_add₀ h.pos.ne']
      rw [mem_ball,dist_zero_right] at hz
      exact hz.le.trans (h.zle (by decide))
    · exact h.mult (Real.exp_pos _).le le_rfl ((control_growth h).trans_eq (zpow_one u).symm)
        (by decide)
  exact (h.mult (norm_nonneg _) le_rfl h₁ (by decide : (-4:ℤ)+4 ≤ 0)).trans_eq (zpow_zero _)

lemma analytic_matrix (hx : x ∈ P.active) (hv : Unit J v) :
    ∃ A : ℂ → Op I, DifferentiableOn ℂ A (ball 0 (u^(40:ℤ))) ∧
    (∀ z ∈ ball (0:ℂ) (u^(40:ℤ)), ‖A z - realDiag (classicalLevels u I x)‖ ≤ u^(-500:ℤ)) ∧
    ∀ t : ℝ, |t| ≤ 1 → A t = P.scaled (line u x v t) := by
  obtain ⟨F,hf,hb,he⟩ := P.extend h (P.active_subset hx) hv (fun _ ht => P.line_mem h hx hv ht)
  let D := realDiag (classicalLevels u I x)
  refine ⟨fun z => D + (scale u:ℂ) • (argument u z • fieldOp I v + F z),?_,?_,?_⟩
  · have hw : DifferentiableOn ℂ (argument u) (ball 0 (u^(40:ℤ))) :=
      (differentiableOn_const ((u^(-600:ℤ):ℝ):ℂ)).mul differentiableOn_id
    exact (differentiableOn_const D).add ((differentiableOn_const (scale u:ℂ)).smul
      ((hw.smul (differentiableOn_const _)).add
        (hf.mono (ball_subset_ball (h.zle (by decide))))))
  · intro z hz
    rw [mem_ball,dist_zero_right] at hz
    have hw : ‖argument u z‖ ≤ u^(-560:ℤ) := by
      rw [argument,norm_mul,complex_norm_real,abs_of_pos (h.zpos _)]
      exact h.mult (norm_nonneg _) le_rfl hz.le (by decide)
    have hh : ‖argument u z • fieldOp I v‖ ≤ u^(-559:ℤ) := by
      rw [norm_smul]
      exact h.mult (norm_nonneg _) hw
        ((P.field_small h (x := v) fun i hi => hv i (P.left_subset hi)).trans_eq
          (zpow_one u).symm) (by decide)
    have hj := hb z (by rw [mem_ball,dist_zero_right];exact hz.trans_le (h.zle (by decide)))
    change ‖D + _ - D‖ ≤ _
    rw [add_sub_cancel_left,scaled_norm h]
    exact h.mult (norm_nonneg _) le_rfl ((norm_add_le _ _).trans
      (h.add_le hh hj (by decide : (-559:ℤ) < -558) (by decide))) (by decide)
  · intro t ht
    have hh := he t (ht.trans ((zpow_zero u).ge.trans (h.zle (by decide))))
    change D + _ = (scale u:ℂ) • (fieldOp I (line u x v t) + _)
    rw [hh, line, shiftBy, field_linear, Complex.ofReal_mul,add_assoc,smul_add _ (fieldOp _ x)]
    unfold D
    rw [scaled_base]
    rfl

end CoreProblem

end Rotation

end Mbl.Heisenberg
