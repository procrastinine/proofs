module

public import Kpz.Profile.WaveSchurCoordinates

/-!
# Real restriction and mixed derivative of the Schur kernel

The sign change in the argument cancels on each product. Both
differentiations of the real kernel are justified by normal
convergence on compact intervals.
-/

@[expose] public section

noncomputable section

open Filter Set Real
open scoped Topology

namespace Kpz.Profile.Schur.Axis

/-- Allow the first and second coordinates of each argument to vary
independently, so the same series can be used for both derivatives. -/
def dot (a : ℕ → ℝ) (X V Y W : ℕ → ℝ → ℝ) (t u : ℝ) (n : ℕ) :=
  a n * (X n t * Y n u) + a (n+1) * (V n t * W n u)

def K (a : ℕ → ℝ) (L c t u : ℝ) :=
  ∑' n, dot a (X a L c) (V a L c) (X a L c) (V a L c) t u n

variable {b : ℝ → ℕ → ℝ} {L R : ℝ} (h : ScalarFlow b) (hL : 0 ≤ L) (c t u : ℝ)

theorem kernel_real (a : ℕ → ℝ) (L : ℝ) :
    kernel a L c (-(exp t:ℂ)) (-(exp u:ℂ)) = (K a L c t u:ℂ) := by
  rw [kernel,K,Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  have hs : ((-1:ℂ)^n)^2 = 1 := by rw [pow_right_comm]; simp
  rw [term,dot,(signs a L c _ n).1,(signs a L c _ n).1,
    (signs a L c _ n).2,(signs a L c _ n).2,
    (cast_pair _ _ _ t n).1,(cast_pair _ _ _ u n).1,
    (cast_pair _ _ _ t n).2,(cast_pair _ _ _ u n).2]
  push_cast
  linear_combination ((a n:ℂ)*X a L c n t*X a L c n u +
    (a (n+1):ℂ)*V a L c n t*V a L c n u) * hs

lemma inside (t : ℝ) : t ∈ Ioo (-(|t|+1)) (|t|+1) :=
  ⟨by linarith [neg_abs_le t],by linarith [le_abs_self t]⟩

include h hL

lemma normal_dot {s : Set ℝ} {A B F G : ℕ → ℝ → ℝ} {t : ℝ}
    (ht : t ∈ s) (ha : Growth s A) (hb : Growth s B) (hf : Growth s F) (hg : Growth s G) :
    Majorant s (fun n u => dot (b L) A B F G t u n) :=
  (((ha.at_point ht).mul hf).weighted h hL).add (((hb.at_point ht).mul hg).shifted h hL)

lemma normal_dot_left {s : Set ℝ} {A B F G : ℕ → ℝ → ℝ} {u : ℝ}
    (hu : u ∈ s) (ha : Growth s A) (hb : Growth s B) (hf : Growth s F) (hg : Growth s G) :
    Majorant s (fun n t => dot (b L) A B F G t u n) :=
  ((ha.mul (hf.at_point hu)).weighted h hL).add ((hb.mul (hg.at_point hu)).shifted h hL)

lemma normal_K :
    Summable (dot (b L) (X (b L) L c) (V (b L) L c) (X (b L) L c) (V (b L) L c) t u) := by
  let R := |t| + |u| + 1
  have ht : t ∈ Ioo (-R) R :=
    ⟨by unfold R; linarith [neg_abs_le t,abs_nonneg u],
      by unfold R; linarith [le_abs_self t,abs_nonneg u]⟩
  have hu : u ∈ Ioo (-R) R :=
    ⟨by unfold R; linarith [neg_abs_le u,abs_nonneg t],
      by unfold R; linarith [le_abs_self u,abs_nonneg t]⟩
  obtain ⟨hx,hv⟩ := growth_coordinates h hL (show 0 < R by unfold R; positivity) c
  exact (normal_dot h hL ht hx hv hx hv).summable hu

theorem derivative_left :
    HasDerivAt (fun l => K (b L) L c l u) (∑' n,
      dot (b L) (fun i => deriv (X (b L) L c i)) (fun i => deriv (V (b L) L c i))
        (X (b L) L c) (V (b L) L c) t u n) t := by
  let R := |t| + |u| + 1
  have hR : 0 < R := by unfold R; positivity
  have ht : t ∈ Ioo (-R) R :=
    ⟨by unfold R; linarith [neg_abs_le t,abs_nonneg u],
      by unfold R; linarith [le_abs_self t,abs_nonneg u]⟩
  have hu : u ∈ Ioo (-R) R :=
    ⟨by unfold R; linarith [neg_abs_le u,abs_nonneg t],
      by unfold R; linarith [le_abs_self u,abs_nonneg t]⟩
  obtain ⟨hx,hv⟩ := growth_coordinates h hL hR c
  have hd := (growth_derivatives h hL hR c).1
  refine (normal_dot_left h hL hu hd (growth_deriv_V h hL hR c) hx hv).derivative
    (f:=fun n l => dot (b L) (X (b L) L c) (V (b L) L c)
      (X (b L) L c) (V (b L) L c) l u n) ht (normal_K h hL c t u) ?_
  intro n x
  obtain ⟨h₁,h₂⟩ := differentiable (b L) L c n
  exact (((h₁ x).hasDerivAt.mul_const _).const_mul _).add
    (((h₂ x).hasDerivAt.mul_const _).const_mul _)

theorem mixed_series :
    HasDerivAt (fun u => deriv (fun l => K (b L) L c l u) t)
      (∑' n, dot (b L) (fun i => deriv (X (b L) L c i)) (fun i => deriv (V (b L) L c i))
        (fun i => deriv (X (b L) L c i)) (fun i => deriv (V (b L) L c i)) t t n) t := by
  rw [funext (fun u => (derivative_left h hL c t u).deriv)]
  have hR : 0 < |t|+1 := by positivity
  obtain ⟨hx,hv⟩ := growth_coordinates h hL hR c
  have hd := (growth_derivatives h hL hR c).1
  have he := growth_deriv_V h hL hR c
  refine (normal_dot h hL (inside t) hd he hd he).derivative
    (f:=fun n u => dot (b L) (fun i => deriv (X (b L) L c i)) (fun i => deriv (V (b L) L c i))
      (X (b L) L c) (V (b L) L c) t u n) (inside t)
    ((normal_dot h hL (inside t) hd he hx hv).summable (inside t)) ?_
  intro n x
  obtain ⟨h₁,h₂⟩ := differentiable (b L) L c n
  exact (((h₁ x).hasDerivAt.const_mul _).const_mul _).add
    (((h₂ x).hasDerivAt.const_mul _).const_mul _)

end Kpz.Profile.Schur.Axis
