import Gacs.Information

/-!
# How much information is also present in a disjoint region?

The information about the label in each of two regions, summed over
the regions, is bounded by the information in the entire system plus
the mutual information between regions. No decoder is assumed here.
-/

noncomputable section

namespace Gacs.Erasure
open Finset Real

variable {H X B E : Type*} [Fintype H] [Fintype X]
    [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]

omit [Fintype X] in
theorem Valid.trans {p q u : X → ℝ} (h : Valid p q) (g : Valid q u) : Valid p u :=
  ⟨h.left,g.right,fun x e => h.ac x (g.ac x e)⟩

theorem information_reference {w : H → ℝ} {p : H → X → ℝ} (h : Ensemble w p)
    (q : X → ℝ) (v : Valid (mix w p) q) :
    ∑ i, w i * kl (p i) q = information w p + kl (mix w p) q := by
  have h1 (i : H) (x : X) : entry (p i x) (q x) =
      entry (p i x) (mix w p x) + p i x * log (mix w p x / q x) := by
    by_cases e : p i x = 0
    · simp [entry,e]
    have hm := mt ((h.row i).ac x) e
    have hq := mt (v.ac x) hm
    rw [entry,entry,log_div e hq,log_div e hm,log_div hm hq]
    ring
  have h2 (i : H) : kl (p i) q = kl (p i) (mix w p) +
      ∑ x, p i x * log (mix w p x / q x) := by
    simp only [kl,h1,sum_add_distrib]
  simp only [h2,mul_add,sum_add_distrib,information]
  congr 1
  simp only [mul_sum,← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro x _
  rw [← sum_mul]
  rfl

omit [DecidableEq B] in
theorem pair_snd (p : B → ℝ) (r : E → ℝ) (hp : ∑ b, p b = 1) :
    push Prod.snd (pairLaw p r) = r := by
  ext e
  rw [push,sum_filter,Fintype.sum_prod_type]
  simp [pairLaw,← sum_mul,hp]

theorem marginal_sum {p : B × E → ℝ} {q : B → ℝ} {r : E → ℝ}
    (h : Valid p (pairLaw q r)) (hp : ∑ x, p x = 1) (hr : ∑ e, r e = 1) :
    kl (push Prod.fst p) q + kl (push Prod.snd p) r ≤ kl p (pairLaw q r) := by
  have v := h.toLift Prod.fst
  rw [pair_lift hr h] at v
  have hb := process v Prod.snd
  rw [pair_snd _ _ ((push_sum _ _).trans hp)] at hb
  rw [pair_chain hr h, add_comm]
  exact add_le_add_left hb _

def spatial (p : X → ℝ) (f : X → B) (g : X → E) :=
  kl (push (fun x => (f x,g x)) p) (pairLaw (push f p) (push g p))

theorem spatial_valid {p : X → ℝ} (h : ∀ x, 0 ≤ p x) (f : X → B) (g : X → E) :
    Valid (push (fun x => (f x,g x)) p) (pairLaw (push f p) (push g p)) := by
  let t := fun x => (f x,g x)
  have h0 : Valid p p := ⟨h,h,fun _ e => e⟩
  refine ⟨(h0.pushforward t).left, fun u => mul_nonneg
    ((h0.pushforward f).left u.1) ((h0.pushforward g).left u.2), ?_⟩
  intro u hu
  by_contra e
  have h1 := push_pos (h0.pushforward t).left Prod.fst e
  have h2 := push_pos (h0.pushforward t).left Prod.snd e
  rw [← push_comp] at h1 h2
  exact (mul_pos h1 h2).ne' hu

theorem spatial_bound {w : H → ℝ} {p : H → X → ℝ} (h : Ensemble w p)
    (f : X → B) (g : X → E) :
    information w (observe p f) + information w (observe p g) ≤
      information w p + spatial (mix w p) f g := by
  let t := fun x => (f x,g x)
  let q := pairLaw (push f (mix w p)) (push g (mix w p))
  have v : Valid (mix w (observe p t)) q := by
    rw [mix_observe]
    exact spatial_valid (mix_left h) f g
  have ht := h.observe t
  rw [information,information,mix_observe,mix_observe,← sum_add_distrib]
  calc
    _ ≤ ∑ i, w i * kl (observe p t i) q := by
      refine sum_le_sum fun i _ => ?_
      rw [← mul_add]
      have he := marginal_sum ((ht.row i).trans v)
        (ht.prob.total i) ((push_sum _ _).trans (mix_mass h))
      unfold observe at he
      rw [← push_comp,← push_comp] at he
      exact mul_le_mul_of_nonneg_left he (h.positive i).le
    _ = _ + spatial (mix w p) f g := by
      rw [information_reference ht q v,mix_observe]
      rfl
    _ ≤ _ := by gcongr; exact information_observe h t

end Gacs.Erasure
