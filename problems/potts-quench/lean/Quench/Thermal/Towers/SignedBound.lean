module

public import Quench.Thermal.Towers.Pole

/-!
# Bounds and signs for the signed transition

Any small positive moment pays for taking absolute values of the
columns. Their sign change and zero total imply that decreasing
observables have a nonnegative transform and increasing ones have a
nonpositive transform.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Real

namespace Quench.Tower

variable {f g w u : ℕ → ℝ} {D : Matrix}

theorem Bound.mul (hf : Bound w f) (hg : Bound u g) :
    Bound (fun i => w i * u i) (fun i => f i * g i) := by
  obtain ⟨A,hA,ha⟩ := hf
  obtain ⟨B,hB,hb⟩ := hg
  refine ⟨A*B,mul_nonneg hA hB,fun i => ?_⟩
  rw [abs_mul,mul_mul_mul_comm A B]
  exact mul_le_mul (ha i) (hb i) (abs_nonneg _) ((abs_nonneg _).trans (ha i))

theorem Bound.scale (hf : Bound w f) (C : ℝ) : Bound w (fun i => C * f i) := by
  obtain ⟨A,hA,ha⟩ := hf
  refine ⟨|C| * A, mul_nonneg (abs_nonneg _) hA,fun i => ?_⟩
  rw [abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (ha i) (abs_nonneg _)

namespace Offsets

variable (o : Offsets) {r s t : ℝ}

theorem amp_bound (ht : 0 < t) : Bound (fun i => J i ^ (1-o.c)) (o.amp t) := by
  have hp := (R_power (by linarith [o.B_mem.2] : 0 < 1+t-o.B) ht).mul
    (R_power o.B_mem.1 o.c_pos)
  have hh := (hp.bound (power_J (1-o.c)) (by linarith)).scale o.k
  unfold amp
  simpa only [mul_assoc] using hh

theorem E_absolute (r : ℝ) (i : ℕ) :
    absolute o.E (o.v r) i = o.amp (2*o.β) i * betaAbs (o.c+r) (-o.δ) i := by
  rw [absolute,betaAbs,← tsum_mul_left]
  refine tsum_congr fun j => ?_
  rw [E,mul_assoc,o.betaTerm_v r,abs_mul,abs_neg,
    abs_of_pos (o.amp_pos (by linarith [o.β_pos]) i),
    show -(i:ℝ)-o.δ = -o.δ-i by ring]

theorem E_column (hr : 0 ≤ r) (hrs : r < s) (hs : o.Strip s) :
    Column o.E (o.v s) (o.v r) := by
  have hu : o.Strip r := ⟨(neg_lt_zero.mpr o.c_pos).trans_le hr,hrs.trans hs.2⟩
  refine ⟨fun i => (o.E_hasSum hr hu i).summable,?_⟩
  have hm := betaAbs_bound (-o.δ) (o.strip_iff.mp hu)
    (by linarith [(o.strip_iff.mp hs).2] : 0 < 1-(o.c+s)) (by linarith)
  have ha := o.amp_bound (by linarith [o.β_pos] : 0 < 2*o.β)
  have he := (((power_J (1-o.c)).mul (power_J (-(1-(o.c+s))))).bound
    (o.v_power hs) (by linarith)).trans (ha.mul hm)
  rwa [show absolute o.E (o.v r) = _ from funext (o.E_absolute r)]

theorem E_bounded (hs : o.Strip s) (hp : 0 < s) : Column o.E (o.v s) ones := by
  have hh := o.E_column le_rfl hp hs
  rwa [show o.v 0 = ones from funext o.v_zero] at hh

theorem E_sub (h : Bound ones f) (i : ℕ) (a : ℝ) :
    HasSum (fun j => o.E j i * (f j - a)) (act o.E f i) := by
  obtain ⟨C,_,hc⟩ := h
  have hh : Summable (fun j => o.E j i * f j) := by
    refine ((o.E_sum i).summable.abs.mul_right C).of_norm_bounded fun j => ?_
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (by simpa [ones] using hc j) (abs_nonneg _)
  have hv := hh.hasSum.sub ((o.E_sum i).mul_right a)
  rw [zero_mul,sub_zero] at hv
  exact hv.congr_fun fun j => mul_sub _ _ _

theorem E_anti (h : Bound ones f) (ha : Antitone f) (i : ℕ) : 0 ≤ act o.E f i := by
  rw [← (o.E_sub h i (f i)).tsum_eq]
  refine tsum_nonneg fun j => ?_
  rcases le_or_gt j i with hj|hj
  · exact mul_nonneg (o.E_sign hj).le (sub_nonneg.mpr (ha hj))
  exact mul_nonneg_of_nonpos_of_nonpos (o.E_neg hj).le (sub_nonpos.mpr (ha hj.le))

theorem E_mono (h : Bound ones f) (ha : Monotone f) (i : ℕ) : act o.E f i ≤ 0 := by
  have he := o.E_anti (h.mono (g := fun i => -f i) fun _ => (abs_neg _).le)
    (fun _ _ hij => neg_le_neg (ha hij)) i
  simpa only [act,mul_neg,tsum_neg,neg_nonneg] using he

end Offsets

end Quench.Tower
end
