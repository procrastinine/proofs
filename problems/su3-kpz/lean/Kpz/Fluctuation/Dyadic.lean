import Kpz.Fluctuation.Relaxation
import Kpz.Fluctuation.Weighted

/-!
# Block measurements for a geometric spin sum

On bisecting an interval, the two approximation errors add with
coefficients of modulus at most one. Their three-halves powers of
length give a net contraction, even when the division into integer
lengths requires rounding.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]


open Kpz.Profile Kpz.Profile.Scatter

open Kpz.Setting Kpz.Experiment Filter Topology
open Kpz.Singlet (expI)
open scoped InnerProductSpace

variable {k n : ℕ} {L R : ℕ → ℕ}

variable {M : ℕ → ℕ} {z : ℕ → ℂ} {ξ : ℂ} {q : Mat (Fin d)}

lemma reach_flat (h : ∀ N, R N + M N ≤ L N) (hR : Sized R) (hM : Sized M)
    (hz : Weak z ξ) (hq : ntr q = 0) : Reach (fun N => flat (h N) (z N) q) := by
  have ha := reach_linear h (hR.add hM) hq
  have hb := reach_linear (fun N => (Nat.le_add_right (R N) (M N)).trans (h N)) hR hq
  refine ((ha.sub hb).smul_limit hz.limit).congr ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [flat_eq,← smul_sub,smul_smul,mul_comm (N:ℂ),mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'),mul_one]

omit [NeZero d] in
lemma part_split {m i j : ℕ} (h : k+m ≤ n) (e : i+j=m) (z : ℂ) (q : Mat (Fin d)) :
    part h z q = relax z^j • part (show k+i ≤ n by omega) z q +
      part (show (k+i)+j ≤ n by omega) z q := by
  subst m
  exact part_add _ _ _

private lemma halve_error (p : ℕ) {a v : ℝ} (ha : 0 < a) (hv : 0 ≤ v) :
    (3/4:ℝ)^p * (a/2) * Real.sqrt (a/2 * v) +
      (3/4:ℝ)^p * (a/2) * Real.sqrt (a/2 * v) ≤
    (3/4:ℝ)^(p+1) * a * Real.sqrt (a*v) := by
  have hh : Real.sqrt (a/2*v) ≤ 3/4 * Real.sqrt (a*v) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    nlinarith
  rw [pow_succ]
  linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ (3/4:ℝ)^p*a by positivity)]

lemma part_approx (hz : Weak z ξ) (hq : ntr q = 0) (p : ℕ)
    (h : ∀ N, R N + M N ≤ L N) (hR : Sized R)
    {b a : ℝ} (hb : Tendsto (scale M) atTop (𝓝 b)) (ha : b*‖ξ‖^2 < a) (ha' : 0 < a) :
    ∃ A : Window d L, Reach A ∧ ∀ᶠ N in atTop,
      nrmA (part (h N) (z N) q - A N) ≤ (3/4:ℝ)^p * a * Real.sqrt (a * ms q) := by
  induction p generalizing M R b a with
  | zero =>
    refine ⟨_,reach_flat h hR ⟨b,hb⟩ hz hq,?_⟩
    filter_upwards [hz.small,(hz.length hb).eventually (gt_mem_nhds ha)] with N hN hN'
    rw [pow_zero,one_mul]
    exact (part_bound (h N) hN.le hq).trans (mul_le_mul hN'.le
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hN'.le (ms_nonneg _)))
      (Real.sqrt_nonneg _) ha'.le)
  | succ p ih =>
    let I := fun N => M N/2
    let J := fun N => M N-I N
    have hi (N : ℕ) : R N + I N ≤ L N := by unfold I; have := h N; omega
    have hj (N : ℕ) : R N + I N + J N ≤ L N := by unfold J I; have := h N; omega
    have e (N : ℕ) : I N + J N = M N := by unfold J I; omega
    have hi' : Tendsto (scale I) atTop (𝓝 (b/2)) := (half_scale hb).1
    have hj' : Tendsto (scale J) atTop (𝓝 (b/2)) := (half_scale hb).2
    have hsm : b/2 * ‖ξ‖^2 < a/2 := by linarith
    obtain ⟨A,hA,h₁⟩ := ih hi hR hi' hsm (half_pos ha')
    obtain ⟨B,hB,h₂⟩ := ih (R:=fun N => R N + I N) hj (hR.add ⟨_,hi'⟩) hj' hsm (half_pos ha')
    refine ⟨_,(hA.smul_limit (hz.powers hj')).add hB,?_⟩
    filter_upwards [hz.small,h₁,h₂] with N hN hA' hB'
    rw [part_split _ (e N),add_sub_add_comm,← smul_sub]
    refine (size_add _ _).trans ((add_le_add ?_ hB').trans (halve_error p ha' (ms_nonneg q)))
    rw [size_smul]
    exact (mul_le_of_le_one_left (size_nonneg _) (relax_le hN.le _)).trans hA'

lemma reach_part (hz : Weak z ξ) (hq : ntr q = 0)
    (h : ∀ N, R N + M N ≤ L N) (hR : Sized R) (hM : Sized M) :
    Reach (fun N => part (h N) (z N) q) := by
  obtain ⟨b,hb⟩ := hM
  let a := |b*‖ξ‖^2|+1
  have ha : b*‖ξ‖^2 < a := by unfold a; linarith [le_abs_self (b*‖ξ‖^2)]
  refine Reach.close fun ε hε => ?_
  have hh := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).mul_const a).mul_const (Real.sqrt (a * ms q))
  rw [zero_mul,zero_mul] at hh
  obtain ⟨p,hp⟩ := (hh.eventually (gt_mem_nhds hε)).exists
  obtain ⟨A,hA,h₁⟩ := part_approx hz hq p h hR hb ha (by unfold a; positivity)
  exact ⟨A,hA,h₁.mono fun _ h => h.trans_lt hp⟩

theorem reach_suffix (hz : Weak z ξ) (hq : ntr q = 0) (hR : Sized R) (hM : Sized M) :
    Reach (L:=fun N => R N + M N) (fun N => suffix (R N) (M N) (z N) q) :=
  reach_part hz hq (fun _ => le_rfl) hR hM

end Kpz.Fluctuation
