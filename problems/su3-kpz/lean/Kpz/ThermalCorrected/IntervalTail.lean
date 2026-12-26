import Kpz.ThermalCorrected.IntervalDensity
import Kpz.ThermalCorrected.MarkedMoments

/-!
# The trace left after exposing cells of bounded length

A list without a long block can be completed to one cell by adding a
single long block. Its probability is therefore controlled by the length
law of a cell. Together with the exponential moment of that law this
bounds the trace of every configuration in which the next cell does not
fit into the prescribed interval.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Rows Kpz.Yangian Kpz.ThermalState Kpz.ThermalState.Block Kpz.Experiment
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport.FiniteRow.Renewal

variable {d n m a k e : ℕ} [NeZero d] {L : Law}

namespace Cluster.Rates

variable (R : Rates L m)

def cellMass := ∑' x : Cell m, Cell.prob L x * Real.exp (R.c*Cell.size x)

lemma cell_exp : Summable (fun x : Cell m => Cell.prob L x * Real.exp (R.c*Cell.size x)) := by
  simpa only [pow_zero,mul_one] using R.cell_moment 0

lemma cellMass_nonneg : 0 ≤ R.cellMass :=
  tsum_nonneg fun x => mul_nonneg (Cell.positive L x).le (Real.exp_pos _).le

/-- Cells of length at least e have exponentially small total mass. -/
theorem long_mass (s : Finset (Cell m)) (h : ∀ x ∈ s, e ≤ Cell.size x) :
    ∑ x ∈ s, Cell.prob L x ≤ R.cellMass * Real.exp (-(R.c*e)) := by
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),Finset.sum_mul]
  refine le_trans (sum_le_sum fun x hx => ?_) (R.cell_exp.sum_le_tsum s
    fun x _ => mul_nonneg (Cell.positive L x).le (Real.exp_pos _).le)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Cell.positive L x).le
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h x hx) R.tilt.le

private def complete (m : ℕ) (js : List ℕ) : Cell m :=
  (js.filterMap fun j => if h : j < m then some ⟨j,h⟩ else none,0)

private lemma complete_blocks {js : List ℕ} (h : ∀ j ∈ js, j < m) :
    Cell.blocks (complete m js) = js ++ [m] := by
  have he : (js.filterMap fun j => if h : j < m then some (⟨j,h⟩ : Fin m) else none).map
      Fin.val = js := by
    induction js with
    | nil => rfl
    | cons j js ih =>
      have hj := h j (by simp)
      rw [List.filterMap_cons_some (b:=(⟨j,hj⟩ : Fin m)) (by simp [hj]),List.map_cons,
        ih fun i hi => h i (by simp [hi])]
  simp only [Cell.blocks,complete,he,zero_add]

theorem short_mass (k : ℕ) :
    ∑ js ∈ Cell.shorts m k, L.product js ≤
      (L.w m)⁻¹ * R.cellMass * Real.exp (-(R.c*k)) := by
  classical
  have hw := L.wpos m
  rw [mul_assoc,← div_eq_inv_mul,le_div_iff₀ hw,Finset.sum_mul]
  have hs {js : List ℕ} (h : js ∈ Cell.shorts m k) : ∀ j ∈ js, j < m := (mem_filter.mp h).2
  have hi : Set.InjOn (complete m) (Cell.shorts m k : Set (List ℕ)) := by
    intro js h js' h' he
    have hb := congrArg Cell.blocks he
    rw [complete_blocks (hs (mem_coe.mp h)),complete_blocks (hs (mem_coe.mp h'))] at hb
    exact List.append_cancel_right hb
  have h := R.long_mass (e:=k) ((Cell.shorts m k).image (complete m)) (by
    intro x hx
    obtain ⟨js,hj,rfl⟩ := mem_image.mp hx
    have hj' := (mem_pieces _ _).mp (mem_filter.mp hj).1
    rw [Cell.size,complete_blocks (hs hj),span_append,span_eq]
    omega)
  rw [sum_image hi] at h
  refine le_trans (le_of_eq (sum_congr rfl fun js hj => ?_)) h
  rw [Cell.prob,complete_blocks (hs hj),product_append]
  simp [Law.product]

/-- Constant for the trace of a configuration whose next cell is too long. -/
def excess := (L.c+L.K+(L.w m)⁻¹)*R.cellMass

lemma excess_nonneg : 0 ≤ R.excess := by
  have := L.cpos
  have := L.bound
  have := L.wpos m
  have := R.cellMass_nonneg
  unfold excess
  positivity

end Cluster.Rates

variable (η : Bond d) (β : ℝ) (T : Scale (Z η β))

/-- The part of a free interval in which the first cell is longer than e. -/
def beyond (m n a k e : ℕ) : Obs d n :=
  ∑ x ∈ (Cell.upTo m k).filter (fun x => ¬ Cell.size x ≤ e), Cell.prob (law η β T) x •
      (cellAt η β n a x * free η β T n (a+Cell.size x) (k-Cell.size x)) +
    ∑ js ∈ Cell.shorts m k, (law η β T).product js • run η β n a js

/-- The part before a selected cut in which the last cell is longer than e. -/
def earlier (m n a k e : ℕ) : Obs d n :=
  ∑ x ∈ (Cell.upTo m k).filter (fun x => ¬ Cell.size x ≤ e), Cell.prob (law η β T) x •
    (selected η β T m n a (k-Cell.size x) * cellAt η β n (a+(k-Cell.size x)) x)

private lemma upTo_filter (he : e ≤ k) :
    (Cell.upTo m k).filter (fun x => Cell.size x ≤ e) = Cell.upTo m e := by
  ext x
  rw [mem_filter,Cell.mem_upTo,Cell.mem_upTo]
  omega

theorem free_expose (m : ℕ) (h : a + k ≤ n) (he : e ≤ k) :
    free η β T n a k =
      ∑ x ∈ Cell.upTo m e, Cell.prob (law η β T) x •
        (cellAt η β n a x * free η β T n (a+Cell.size x) (k-Cell.size x)) +
      beyond η β T m n a k e := by
  rw [free_first η β T m h,beyond,← add_assoc,← upTo_filter he,
    sum_filter_add_sum_filter_not]

theorem selected_expose (hk : 0 < k) (h : a + k ≤ n) (he : e ≤ k) :
    selected η β T m n a k =
      ∑ x ∈ Cell.upTo m e, Cell.prob (law η β T) x •
        (selected η β T m n a (k-Cell.size x) *
          cellAt η β n (a+(k-Cell.size x)) x) + earlier η β T m n a k e := by
  rw [selected_last η β T hk h,earlier,← upTo_filter he,sum_filter_add_sum_filter_not]

variable (R : Cluster.Rates (law η β T) m)

theorem beyond_weighted (h : a + k ≤ n) (he : e ≤ k) :
    ∃ w, w ≤ R.excess * Real.exp (-(R.c*e)) ∧
      Weighted a (a+k) w (beyond η β T m n a k e) := by
  refine ⟨_,?_,(Weighted.sum fun x hx => ((cellAt_weighted η β ?_).mul
      ((free_weighted η β T ?_).widen le_rfl ?_) (Nat.le_add_right ..) ?_).smul
        (Cell.positive (law η β T) x).le).add
    (Weighted.sum fun js hj => ((run_weighted η β ?_).widen le_rfl ?_).smul
      ((law η β T).product_pos js).le)⟩
  · have h₁ := R.long_mass (e:=e) ((Cell.upTo m k).filter (fun x => ¬ Cell.size x ≤ e))
      (fun x hx => (not_le.mp (mem_filter.mp hx).2).le)
    have h₂ := R.short_mass k
    have h₃ : ∑ x ∈ (Cell.upTo m k).filter (fun x => ¬ Cell.size x ≤ e),
        Cell.prob (law η β T) x * (1*(law η β T).u (k-Cell.size x)) ≤
        ((law η β T).c+(law η β T).K) *
          (R.cellMass * Real.exp (-(R.c*e))) := by
      refine le_trans (sum_le_sum fun x _ => ?_)
        ((Finset.sum_mul ..).symm.trans_le ((mul_comm _ _).trans_le
          (mul_le_mul_of_nonneg_left h₁ (add_nonneg (law η β T).cpos.le (law η β T).bound))))
      rw [one_mul]
      exact mul_le_mul_of_nonneg_left ((law η β T).upper _) (Cell.positive _ x).le
    have h₄ : ((law η β T).w m)⁻¹ * R.cellMass * Real.exp (-(R.c*k)) ≤
        ((law η β T).w m)⁻¹ * R.cellMass * Real.exp (-(R.c*e)) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
        (mul_le_mul_of_nonneg_left (by exact_mod_cast he) R.tilt.le))) ?_
      have := (law η β T).wpos m
      have := R.cellMass_nonneg
      positivity
    simp only [mul_one]
    unfold Cluster.Rates.excess
    linarith only [h₂,h₃,h₄]
  all_goals
    first
    | (have hx' := Cell.mem_upTo.mp (mem_filter.mp hx).1; omega)
    | (have hj' := (mem_pieces _ _).mp (mem_filter.mp hj).1; omega)

theorem earlier_weighted (h : a + k ≤ n) :
    ∃ w, w ≤ R.excess * Real.exp (-(R.c*e)) ∧
      Weighted a (a+k) w (earlier η β T m n a k e) := by
  refine ⟨_,?_,Weighted.sum fun x hx => ((selected_weighted η β T ?_).mul
      ((cellAt_weighted η β ?_).widen le_rfl ?_) (Nat.le_add_right ..) ?_).smul
        (Cell.positive (law η β T) x).le⟩
  · have h₁ := R.long_mass (e:=e) ((Cell.upTo m k).filter (fun x => ¬ Cell.size x ≤ e))
      (fun x hx => (not_le.mp (mem_filter.mp hx).2).le)
    refine le_trans (sum_le_sum (g:=fun x => Cell.prob (law η β T) x *
      ((law η β T).c+(law η β T).K)) fun x _ => ?_) ?_
    · rw [mul_one]
      exact mul_le_mul_of_nonneg_left ((Cell.cutMass_le _ _ _).trans ((law η β T).upper _))
        (Cell.positive _ x).le
    · rw [← Finset.sum_mul,mul_comm]
      have hw := (inv_pos.mpr ((law η β T).wpos m)).le
      have hc := add_nonneg (law η β T).cpos.le (law η β T).bound
      refine (mul_le_mul_of_nonneg_left h₁ hc).trans ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hw) R.cellMass_nonneg
  all_goals
    have hx' := Cell.mem_upTo.mp (mem_filter.mp hx).1
    omega

end Kpz.ThermalTransport.FiniteRow.Renewal
