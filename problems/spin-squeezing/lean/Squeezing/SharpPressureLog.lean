module

public import Squeezing.ProductEnergyTrajectory

@[expose] public section

/-!
# Relative entropy from an inequality for resolvents

The integral of p²/(q+tp) up to t=R, less p log R, converges to
p log(p/q). Differentiating the finite sum of logarithms lets us use
the comparison even when the first density has a kernel.
-/

noncomputable section
namespace Squeezing.SharpPressure

open Finset Filter
open scoped Topology

def divTerm (p q : ℝ) := p*(Real.log p - Real.log q)
def slope (p q t : ℝ) := p^2/(q+t*p)
def path (p q t : ℝ) := p*(Real.log (q+t*p) - Real.log q)

theorem path_deriv {p q t : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (ht : 0 ≤ t) :
    HasDerivAt (path p q) (slope p q t) t := by
  have hh := (((((hasDerivAt_id' t).mul_const p).const_add q).log
    (by change q+t*p ≠ 0; positivity)).sub_const (Real.log q)).const_mul p
  rw [one_mul,←mul_div_assoc,←sq] at hh
  exact hh

theorem path_limit {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    Tendsto (fun t => path p q t - p*Real.log t) atTop (𝓝 (divTerm p q)) := by
  rcases hp.eq_or_lt with h|h
  · subst p
    simp [path,divTerm]
  have ht := ((tendsto_const_nhds (x:=q)).div_atTop tendsto_id).add_const p
  rw [zero_add] at ht
  apply (((ht.log h.ne').sub_const (Real.log q)).const_mul p).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [id,show q / t + p = (q+t*p)/t by field_simp,Real.log_div (by positivity) ht.ne',path]
  ring

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {p q : ι → ℝ} {r s w : κ → ℝ}

/-- The two sums may have different index sets, and the second one
may have an extra overlap weight. -/
theorem div_le (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (hr : ∀ j, 0 ≤ r j) (hs : ∀ j, 0 < s j)
    (hm : ∑ i, p i = ∑ j, w j*r j)
    (h : ∀ t : ℝ, 0 ≤ t → (∑ i, slope (p i) (q i) t) ≤
      ∑ j, w j * slope (r j) (s j) t) :
    ∑ i, divTerm (p i) (q i) ≤ ∑ j, w j * divTerm (r j) (s j) := by
  let f := fun t => (∑ j, w j * path (r j) (s j) t) - ∑ i, path (p i) (q i) t
  let g := fun t => (∑ j, w j * slope (r j) (s j) t) - ∑ i, slope (p i) (q i) t
  have hf (t : ℝ) (ht : 0 ≤ t) : HasDerivAt f (g t) t := by
    have hu := HasDerivAt.sum (u:=univ) fun i _ => path_deriv (hp i) (hq i) ht
    have hv := HasDerivAt.sum (u:=univ) fun j _ =>
      (path_deriv (hr j) (hs j) ht).const_mul (w j)
    convert! hv.sub hu using 1
    ext x
    simp only [f,Pi.sub_apply,Finset.sum_apply]
  have hg : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hf t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => sub_nonneg.mpr (h t (interior_subset ht)))
  have hl := tendsto_finsetSum univ fun i _ => path_limit (hp i) (hq i)
  have hu := tendsto_finsetSum univ fun j _ => (path_limit (hr j) (hs j)).const_mul (w j)
  apply le_of_tendsto_of_tendsto hl hu
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  have hh := hg (show (0:ℝ) ∈ Set.Ici (0:ℝ) from le_rfl) ht ht
  have hz : f 0 = 0 := by simp [f,path]
  rw [hz] at hh
  simp only [mul_sub,←mul_assoc (w _) (r _),sum_sub_distrib,←sum_mul,hm]
  unfold f at hh
  linarith only [hh]

theorem variational {L : ℝ} (v : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ i, 0 < q i) (ht : ∑ i, p i = 1)
    (hz : (∑ i, q i * Real.exp (v i)) ≤ Real.exp L) :
    (∑ i, p i*v i) - L ≤ ∑ i, divTerm (p i) (q i) := by
  let a := fun i => q i * Real.exp (v i) / Real.exp L
  have ha : ∑ i, a i ≤ 1 := by
    unfold a
    rw [←sum_div,div_le_iff₀ (Real.exp_pos _),one_mul]
    exact hz
  have hi (i) : p i * v i - p i * L ≤ divTerm (p i) (q i) + (a i - p i) := by
    have hu : 0 < a i := div_pos (mul_pos (hq i) (Real.exp_pos _)) (Real.exp_pos _)
    rcases (hp i).eq_or_lt with h|h
    · rw [←h,divTerm]
      simpa using hu.le
    have hh := Real.log_le_sub_one_of_pos (div_pos hu h)
    rw [Real.log_div hu.ne' h.ne',show Real.log (a i) =
      Real.log (q i) + v i - L by
        unfold a
        rw [Real.log_div (mul_pos (hq i) (Real.exp_pos _)).ne'
          (Real.exp_pos _).ne',Real.log_mul (hq i).ne' (Real.exp_pos _).ne',
          Real.log_exp,Real.log_exp]] at hh
    have hb := mul_le_mul_of_nonneg_right hh h.le
    rw [sub_mul _ (1:ℝ),div_mul_cancel₀ _ h.ne',one_mul] at hb
    unfold divTerm
    linarith only [hb]
  have hh := sum_le_sum (s:=univ) fun i _ => hi i
  rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,←sum_mul,ht,one_mul] at hh
  exact hh.trans (add_le_of_nonpos_right (sub_nonpos.mpr ha))

end Squeezing.SharpPressure
