module

public import Quench.Thermal.Towers.Source

/-!
# The invariant law of the lower family

The transition is reversible for a summable product of two gamma
ratios. We normalize it and verify invariance of all bounded
observables. Moments of order less than γ are finite.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Real

namespace Quench.Tower

def ones (_ : ℕ) : ℝ := 1

theorem ones_bound : Bound ones ones := Bound.self fun _ => zero_le_one

theorem bounded_of_le {f : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, |f i| ≤ C) :
    Bound ones f := ⟨C,hC,fun i => by rw [ones,mul_one];exact h i⟩

namespace Offsets

variable (o : Offsets) {r : ℝ} {f : ℕ → ℝ}

def stationary (i : ℕ) := R o.c 1 i * R (2*o.α) o.B i
def law (i : ℕ) := o.stationary i / ∑' j, o.stationary j
def mean (f : ℕ → ℝ) := ∑' i, o.law i * f i

theorem stationary_power : Power o.stationary (-1-o.γ) := by
  have hh := (R_power o.c_pos zero_lt_one).mul
    (R_power (by linarith [o.positive] : 0 < 2*o.α) o.B_mem.1)
  rw [show o.c-1+(2*o.α-o.B) = -1-o.γ by unfold γ c δ B;ring] at hh
  exact hh

theorem stationary_pos (i : ℕ) : 0 < o.stationary i := o.stationary_power.pos i

theorem stationary_sum : Summable o.stationary :=
  o.stationary_power.sum (by linarith [o.γ_pos])

theorem stationary_total : 0 < ∑' i, o.stationary i :=
  (o.stationary_pos 0).trans_le (o.stationary_sum.le_tsum 0
    fun i _ => (o.stationary_pos i).le)

theorem law_pos (i : ℕ) : 0 < o.law i := div_pos (o.stationary_pos i) o.stationary_total

theorem law_sum : HasSum o.law 1 := by
  have hh := o.stationary_sum.hasSum.div_const (∑' i, o.stationary i)
  rw [div_self o.stationary_total.ne'] at hh
  exact hh

theorem law_moment (hr : o.Strip r) (hu : r < o.γ) :
    Summable fun i => o.law i * o.v r i :=
  ((o.stationary_power.mul (o.v_power hr)).sum (by linarith)).div_const
    (∑' i, o.stationary i) |>.congr fun i => by rw [law,div_mul_eq_mul_div]

theorem balance (i j : ℕ) : o.law i * o.P j i = o.law j * o.P i j := by
  have hc := G_pos o.c_pos i
  have hd := G_pos o.c_pos j
  have ha := G_pos (by linarith [o.positive] : 0 < 2*o.α) i
  have hb := G_pos (by linarith [o.positive] : 0 < 2*o.α) j
  have hi := G_pos o.B_mem.1 i
  have hj := G_pos o.B_mem.1 j
  unfold law stationary P D amp betaTerm
  rw [o.α_shift,add_left_comm (j:ℝ) i (2*o.α)]
  unfold R
  field_simp

theorem invariant (j : ℕ) : HasSum (fun i => o.law i * o.P j i) (o.law j) := by
  have h := (o.P_hasSum j).mul_left (o.law j)
  rw [mul_one] at h
  exact h.congr_fun fun i => o.balance i j

theorem mean_sum (hf : Bound ones f) : Summable (fun i => o.law i * f i) := by
  obtain ⟨C,_,hc⟩ := hf
  refine (o.law_sum.summable.mul_right C).of_norm_bounded fun i => ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (o.law_pos _)]
  exact mul_le_mul_of_nonneg_left (by simpa [ones] using hc i) (o.law_pos _).le

theorem P_ones : act o.P ones = ones := by
  funext i
  simpa [act,ones] using (o.P_hasSum i).tsum_eq

theorem P_bounded : Column o.P ones ones := by
  have h := o.P_column o.strip_zero
  rwa [show o.v 0 = ones from funext o.v_zero] at h

theorem P_bound {C : ℝ} (hf : ∀ i, |f i| ≤ C) (i : ℕ) : |act o.P f i| ≤ C := by
  have hc := (abs_nonneg _).trans (hf 0)
  have hs := (o.P_bounded.map (bounded_of_le hc hf)).sum i
  refine (abs_sum hs).trans ((hs.abs.tsum_le_tsum (fun j => ?_)
    ((o.P_hasSum i).summable.mul_right C)).trans_eq ?_)
  · rw [abs_mul,abs_of_pos (o.P_pos _ _)]
    exact mul_le_mul_of_nonneg_left (hf j) (o.P_pos _ _).le
  rw [tsum_mul_right,(o.P_hasSum i).tsum_eq,one_mul]

theorem joint_sum : Summable (fun p : ℕ × ℕ => o.law p.1 * o.P p.2 p.1) := by
  refine (summable_prod_of_nonneg
    (show 0 ≤ (fun p : ℕ × ℕ => o.law p.1 * o.P p.2 p.1) from fun p =>
      (mul_pos (o.law_pos p.1) (o.P_pos p.2 p.1)).le)).mpr ⟨?_,?_⟩
  · intro i
    exact (o.P_hasSum i).summable.mul_left (o.law i)
  refine o.law_sum.summable.congr fun i => ?_
  change o.law i = ∑' j, o.law i * o.P j i
  rw [tsum_mul_left,(o.P_hasSum i).tsum_eq,mul_one]

theorem mean_act (hf : Bound ones f) : o.mean (act o.P f) = o.mean f := by
  let u (i j : ℕ) := o.law i * (o.P j i * f j)
  have hs : Summable (Function.uncurry u) := by
    obtain ⟨C,_,h⟩ := hf
    refine (o.joint_sum.mul_right C).of_norm_bounded fun p => ?_
    change ‖o.law p.1 * (o.P p.2 p.1 * f p.2)‖ ≤ _
    rw [← mul_assoc,Real.norm_eq_abs,abs_mul,
      abs_of_pos (mul_pos (o.law_pos _) (o.P_pos _ _))]
    exact mul_le_mul_of_nonneg_left (by simpa [ones] using h p.2)
      (mul_pos (o.law_pos _) (o.P_pos _ _)).le
  calc
    o.mean (act o.P f) = ∑' i, ∑' j, u i j := by simp only [mean,act,u,tsum_mul_left]
    _ = ∑' j, ∑' i, u i j := hs.tsum_comm.symm
    _ = o.mean f := by
      refine tsum_congr fun j => ?_
      simp only [u,← mul_assoc,tsum_mul_right,(o.invariant j).tsum_eq]

end Offsets

end Quench.Tower
end
