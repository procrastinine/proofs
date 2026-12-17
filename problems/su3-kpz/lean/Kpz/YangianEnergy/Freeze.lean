import Kpz.YangianEnergy.Taylor

/-!
# One more order of contact through a fresh gate

If a path vanishes through order n, then through order n+1 a
multiplying factor can be replaced by its constant coefficient.
The same observation applies when the path agrees with another
path which is unchanged by the gate.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped Matrix.Norms.Operator ContDiff

namespace Kpz.Yangian.Periodic

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f g p q : ℝ → Mat ι} {n : ℕ}

namespace Same

lemma freeze_left (he : Same n f (fun _ => 0)) (hf : Smooth f) (hp : Smooth p) :
    Same (n+1) (fun t => p t * f t) (fun t => p 0 * f t) := by
  intro k hk
  rw [iteratedDeriv_fun_mul (smooth_at hp k _) (smooth_at hf k _),
    iteratedDeriv_const_mul _ (smooth_at hf k _), Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    rw [he (k-i) (by omega), iteratedDeriv_const]
    simp
  · simp

lemma freeze_right (he : Same n f (fun _ => 0)) (hf : Smooth f) (hq : Smooth q) :
    Same (n+1) (fun t => f t * q t) (fun t => f t * q 0) := by
  intro k hk
  rw [iteratedDeriv_fun_mul (smooth_at hf k _) (smooth_at hq k _),
    iteratedDeriv_fun_mul (smooth_at hf k _) (g := fun _ => q 0) contDiffAt_const]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  by_cases h : i = k
  · subst i
    simp
  · rw [he i (by omega), iteratedDeriv_const]
    simp

theorem freeze (h : Same n f g) (hf : Smooth f) (hg : Smooth g) (hp : Smooth p) (hq : Smooth q)
    (hc : ∀ t, p t * g t * q t = p 0 * g t * q 0) :
    Same (n+1) (fun t => p t * f t * q t) (fun t => p 0 * f t * q 0) := by
  let E := fun t => f t - g t
  have hs : Smooth E := hf.sub hg
  have hz : Same n E (fun _ => 0) := by
    exact (h.sub (refl g) hf hg hg hg).trans (of_eq fun _ => sub_self _)
  have h₁ := (hz.freeze_left hs hp).right (hp.mul hs) (contDiff_const.mul hs) hq
  have h₂ : Same n (fun t => p 0 * E t) (fun _ => 0) :=
    (hz.left hs contDiff_const (p := fun _ => p 0) contDiff_const).trans (of_eq fun _ => mul_zero _)
  have h₃ := h₁.trans (h₂.freeze_right (contDiff_const.mul hs) hq)
  have h₄ := h₃.add (of_eq hc) ((hp.mul hs).mul hq)
    ((contDiff_const.mul hs).mul contDiff_const) ((hp.mul hg).mul hq)
    ((contDiff_const.mul hg).mul contDiff_const)
  simpa only [E, mul_sub, sub_mul, sub_add_cancel] using h₄

end Same

lemma commute_iterated {M : Mat ι} (hf : Smooth f) (h : ∀ t, Commute M (f t)) (n : ℕ) (u : ℝ) :
    Commute M (iteratedDeriv n f u) := by
  have he := iterated_linear ((adM M).restrictScalars ℝ) hf n u
  have hz : (fun t => ((adM M).restrictScalars ℝ) (f t)) = fun _ => 0 :=
    funext fun t => ad_eq_zero (h t).eq
  rw [hz, iteratedDeriv_const] at he
  apply sub_eq_zero.mp
  exact he.symm.trans (by simp)

lemma same_commute {M : Mat ι} (h : Same n f g) (hg : Smooth g)
    (hc : ∀ u, Commute M (g u)) : Commute M (iteratedDeriv n f 0) := by
  rw [h n le_rfl]
  exact commute_iterated hg hc n _

end Kpz.Yangian.Periodic
