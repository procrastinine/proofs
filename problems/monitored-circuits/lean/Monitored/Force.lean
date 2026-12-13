module

public import Monitored.Proposals

/-!
# How many additional pairs can forced retention create?
-/

@[expose] public section
noncomputable section

open Finset Monitored.Bonds

namespace Monitored.Exclusion

variable {E : Type*} [Fintype E] [DecidableEq E] {C : E → E → Prop}

theorem released (hc : Conflicts C) (x : Sample E) (e f : E)
    (h : Retain C (force C e x) f) (hne : f ≠ e) (hn : ¬Retain C x f) :
    ∃ j, C e j ∧ x j = true ∧ C j f := by
  have he : ¬ C e f := fun h' => by
    have hr := h.1
    rw [force,keep_of _ _ h'] at hr
    simp [hne] at hr
  have hx : x f = true := (force_out _ he).symm.trans h.1
  have hi : ¬ ∀ j, j ≠ f → C f j → x j = false := fun h' => hn ⟨hx,h'⟩
  push Not at hi
  obtain ⟨j,hj,hc',hx'⟩ := hi
  refine ⟨j,?_,by simpa using hx',hc.symm _ _ hc'⟩
  by_contra hn'
  exact hx' ((force_out _ hn').symm.trans (h.2 j hj hc'))

def hits (C : E → E → Prop) (w : E → ℝ) (x : Sample E) :=
  ∑ f, w f * active C x f

omit [DecidableEq E] in
theorem hits_nonneg {w : E → ℝ} (hw : ∀ f, 0 ≤ w f) (x : Sample E) : 0 ≤ hits C w x :=
  sum_nonneg fun _ _ => mul_nonneg (hw _) (flag_nonneg _)

def liberated (C : E → E → Prop) (e : E) (x : Sample E) (j f : E) :=
  (flag (C e j) * flag (x j = true)) * (flag (C j f) * active C (force C e x) f)

omit [Fintype E] in
theorem liberated_nonneg (e : E) (x : Sample E) (j f : E) :
    0 ≤ liberated C e x j f :=
  mul_nonneg (mul_nonneg (flag_nonneg _) (flag_nonneg _))
    (mul_nonneg (flag_nonneg _) (flag_nonneg _))

theorem releases (hc : Conflicts C) {w : E → ℝ} (hw : ∀ f, 0 ≤ w f) (hw' : ∀ f, w f ≤ 1)
    (x : Sample E) (e f : E) :
    w f * active C (force C e x) f ≤
      w f * active C x f + flag (f = e) + ∑ j, liberated C e x j f := by
  have hz : 0 ≤ ∑ j, liberated C e x j f :=
    sum_nonneg fun _ _ => liberated_nonneg _ _ _ _
  have ha : 0 ≤ w f * active C x f := mul_nonneg (hw f) (flag_nonneg _)
  have hb : 0 ≤ flag (f = e) := flag_nonneg _
  by_cases h : Retain C (force C e x) f
  · rw [show active C (force C e x) f = 1 from flag_true h,mul_one]
    by_cases he : f = e
    · linarith [flag_true he, hw' f]
    by_cases ho : Retain C x f
    · rw [show active C x f = 1 from flag_true ho,mul_one]
      linarith
    obtain ⟨j,h₁,h₂,h₃⟩ := released hc x e f h he ho
    have hs := single_le_sum (s := univ) (f := fun j => liberated C e x j f)
      (fun _ _ => liberated_nonneg _ _ _ _) (mem_univ j)
    have hj : liberated C e x j f = 1 := by
      simp only [liberated,active,flag_true h₁,flag_true h₂,flag_true h₃,flag_true h,one_mul]
    linarith [hw' f]
  · rw [show active C (force C e x) f = 0 from flag_false h,mul_zero]
    exact add_nonneg (add_nonneg ha hb) hz

theorem forced_hits (hc : Conflicts C) {w : E → ℝ} (hw : ∀ f, 0 ≤ w f)
    (hw' : ∀ f, w f ≤ 1) (x : Sample E) (e : E) :
    hits C w (force C e x) ≤ hits C w x + 1 + 2 * cost C x e := by
  have h := sum_le_sum (s := univ) fun f _ => releases hc hw hw' x e f
  have he : (∑ f, flag (f = e)) = 1 := by
    rw [sum_eq_single e]
    · exact flag_true rfl
    · exact fun j _ hj => flag_false hj
    · simp
  simp only [sum_add_distrib,he] at h
  apply h.trans
  apply add_le_add_right
  rw [sum_comm,cost,mul_sum]
  refine sum_le_sum fun j _ => ?_
  simp only [liberated,← mul_sum]
  rw [mul_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left (hc.packing _ _) (mul_nonneg (flag_nonneg _) (flag_nonneg _))

end Monitored.Exclusion
