module

public import Mbl.Heisenberg.Preparation.Velocity

/-!
# Continuing the perturbation and its finite differences on a common disc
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
variable (P : CoreProblem u I M J) (h : Size u r J)

def shiftBy (u : ℝ) (v : Sample) (t : ℝ) : Sample := (u^(-600:ℤ) * t) • v

def line (u : ℝ) (x v : Sample) (t : ℝ) : Sample := x + shiftBy u v t

def argument (u : ℝ) (z : ℂ) : ℂ := ((u^(-600:ℤ):ℝ):ℂ) * z

include h

lemma shift_le {t : ℝ} (ht : |t| ≤ u^(100:ℤ)) : |u^(-600:ℤ)*t| ≤ u^(-500:ℤ) := by
  rw [abs_mul,abs_of_pos (h.zpos _)]
  exact h.mult (abs_nonneg _) le_rfl ht (by decide)

lemma argument_le {z : ℂ} (hz : ‖z‖ ≤ u^(200:ℤ)) : ‖argument u z‖ ≤ u^(-400:ℤ) := by
  rw [argument,norm_mul,complex_norm_real,abs_of_pos (h.zpos _)]
  exact h.mult (norm_nonneg _) le_rfl hz (by decide)

lemma near_line (x : Sample) (hv : Unit J v) {t : ℝ} (ht : |t| ≤ u^(100:ℤ)) :
    ∀ z ∈ J, |line u x v t z - x z| ≤ u^(-300:ℤ) := by
  intro z hz
  exact (field_displacement (v := v) hv (show line u x v t = x + (u^(-600:ℤ) * t) • v
    from rfl) z hz).trans ((shift_le h ht).trans (h.zle (by decide)))

lemma line_mem (hx : x ∈ P.active) (hv : Unit J v) {t : ℝ} (ht : |t| ≤ u^(100:ℤ)) :
    line u x v t ∈ P.domain :=
  P.near_domain hx fun z hz => (near_line h x hv ht z hz).trans (h.zle (by decide))

/-- A value and its coordinate translates extend along the same line. -/
lemma extend (hx : x ∈ P.domain) (hv : Unit J v)
    (hm : ∀ t : ℝ, |t| ≤ u^(100:ℤ) → line u x v t ∈ P.domain) :
    ∃ F : ℂ → Op I, DifferentiableOn ℂ F (ball 0 (u^(200:ℤ))) ∧
    (∀ z ∈ ball (0:ℂ) (u^(200:ℤ)), ‖F z‖ ≤ u^(-900:ℤ)) ∧
    ∀ t : ℝ, |t| ≤ u^(100:ℤ) → F t = P.V (line u x v t) := by
  obtain ⟨Y,hY,hb,h0,he⟩ := P.disk h hx hv
  have hw : Set.MapsTo (argument u) (ball 0 (u^(200:ℤ))) (closedBall 0 (u^(-150:ℤ))) := by
    intro z hz
    rw [mem_ball,dist_zero_right] at hz
    exact mem_closedBall.mpr ((dist_zero_right _).le.trans
      ((argument_le h hz.le).trans (h.zle (by decide))))
  refine ⟨Y ∘ argument u,hY.comp ((differentiableOn_const _).mul differentiableOn_id) hw,
    fun z hz => hb _ (hw hz),?_⟩
  intro t ht
  rw [Function.comp_apply,argument,← Complex.ofReal_mul]
  exact he _ ((shift_le h ht).trans (h.zle (by decide))) (hm t ht)

lemma extend_axis (hx : x ∈ P.active) (hv : Unit J v) (i : ↥I) :
    ∃ F : ℂ → Op I, DifferentiableOn ℂ F (ball 0 (u^(200:ℤ))) ∧
    (∀ z ∈ ball (0:ℂ) (u^(200:ℤ)), ‖F z‖ ≤ u^(-900:ℤ)) ∧
    ∀ t : ℝ, |t| ≤ u^(100:ℤ) → F t = P.V (line u x v t + increment u r • axis i) := by
  have he (t : ℝ) : line u (x + increment u r • axis i) v t =
      line u x v t + increment u r • axis i := add_right_comm _ _ _
  obtain ⟨F,hf,hb,hg⟩ := P.extend h
    (P.move_domain h hx (self_close h x) i) hv (fun t ht => by
      rw [he]
      exact P.move_domain h hx (near_line h x hv ht) i)
  exact ⟨F,hf,hb,fun t ht => (hg t ht).trans (congrArg _ (he t))⟩

/-- A crude estimate on the analytic continuation of a coordinate
difference. We will improve it using bounds on its real diameter. -/
lemma diff_bound {D E : Op I} (hd : ‖D‖ ≤ u^(-900:ℤ)) (he : ‖E‖ ≤ u^(-900:ℤ))
    (i : ↥I) :
    ‖fieldOp I (axis i) + (increment u r:ℂ)⁻¹ • (D-E)‖ ≤ u^(10*(corePower r:ℤ)+1) := by
  refine (norm_add_le _ _).trans (h.add (i := 10*(corePower r:ℤ)) ?_ ?_)
  · exact (axis_norm I i).trans ((zpow_zero u).ge.trans (h.zle (by omega)))
  · rw [norm_smul,norm_inv,complex_norm_real,abs_of_pos (increment_pos h),increment,zpow_neg,
      inv_inv]
    exact mul_le_of_le_one_right (h.zpos _).le
      ((norm_sub_le _ _).trans ((h.add hd he).trans (h.zunit (by decide))))

lemma extend_velocity (hx : x ∈ P.active) (hv : Unit J v) :
    ∃ G : ℂ → Op I, DifferentiableOn ℂ G (ball 0 (u^(200:ℤ))) ∧
    (∀ z ∈ ball (0:ℂ) (u^(200:ℤ)), ‖G z‖ ≤ u^(10*(corePower r:ℤ)+2)) ∧
    ∀ t : ℝ, |t| ≤ u^(100:ℤ) → G t = P.velocity r (line u x v t) v := by
  obtain ⟨F,hF,hb,hg⟩ := P.extend h (P.active_subset hx) hv (fun _ ht => P.line_mem h hx hv ht)
  choose G hG hB hE using P.extend_axis h hx hv
  let Z (z : ℂ) (i : ↥I) := (v i:ℂ) • (fieldOp I (axis i) +
    (increment u r:ℂ)⁻¹ • (G i z - F z))
  refine ⟨fun z => ∑ i, Z z i,?_,?_,?_⟩
  · exact DifferentiableOn.fun_sum fun i _ => (differentiableOn_const (v i:ℂ)).smul
      ((differentiableOn_const _).add ((differentiableOn_const (increment u r:ℂ)⁻¹).smul ((hG i).sub hF)))
  · intro z hz
    refine (norm_sum_le _ _).trans ?_
    have he (i : ↥I) (_ : i ∈ univ) : ‖Z z i‖ ≤ u^(10*(corePower r:ℤ)+1) := by
      dsimp only [Z]
      rw [norm_smul,complex_norm_real]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hv i (P.left_subset i.property))).trans
        (diff_bound h (hB i z hz) (hb z hz) i)
    refine (sum_le_card_nsmul _ _ _ he).trans ?_
    rw [card_univ,Fintype.card_coe,nsmul_eq_mul]
    exact h.raise (h.card_le P.left_subset) (by omega)
  · intro t ht
    refine sum_congr rfl fun i _ => ?_
    dsimp only [Z]
    rw [hE i t ht,hg t ht,generator,differ]

end CoreProblem

end Rotation

end Mbl.Heisenberg
