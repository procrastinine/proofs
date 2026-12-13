module

public import Monitored.Bonds
public import Mathlib.Tactic.Linarith

/-!
# Proposals and isolated pairs in a conflict graph
-/

@[expose] public section
noncomputable section

open Finset Monitored.Bonds

namespace Monitored.Exclusion

variable {E : Type*} [Fintype E] [DecidableEq E]

def Retain (C : E → E → Prop) (x : Sample E) (e : E) :=
  x e = true ∧ ∀ j, j ≠ e → C e j → x j = false

def active (C : E → E → Prop) (x : Sample E) (e : E) := flag (Retain C x e)

def cost (C : E → E → Prop) (x : Sample E) (e : E) :=
  ∑ j, flag (C e j) * flag (x j = true)

def loadAt (P : Bonds E) (C : E → E → Prop) (e : E) :=
  ∑ j, flag (C e j) * P.p j

structure Conflicts (C : E → E → Prop) : Prop where
  refl (e) : C e e
  symm (e f) : C e f → C f e
  packing (x : Sample E) (e : E) : ∑ f, flag (C e f) * active C x f ≤ 2

variable {C : E → E → Prop}

omit [DecidableEq E] in
theorem cost_nonneg (x : Sample E) (e : E) : 0 ≤ cost C x e :=
  sum_nonneg fun _ _ => mul_nonneg (flag_nonneg _) (flag_nonneg _)

theorem active_le (P : Bonds E) (e : E) :
    P.avg (fun x => active C x e) ≤ P.p e := by
  rw [← P.marginal]
  exact P.prob_mono fun _ h => h.1

theorem active_ge (P : Bonds E) (e : E) (h : loadAt P C e ≤ 1/2) :
    P.p e / 2 ≤ P.avg (fun x => active C x e) := by
  let R := fun x : Sample E => ∀ j, j ≠ e → C e j → x j = false
  have he : P.avg (fun x => active C x e) = P.prob R * P.p e := by
    simp only [active,Retain,flag_and,mul_comm (flag (_ = true))]
    apply P.independent_bit e (fun x => flag (R x))
    intro x y h
    exact congrArg flag (propext ⟨fun u i hi hi' => (h i hi).symm.trans (u i hi hi'),
      fun u i hi hi' => (h i hi).trans (u i hi hi')⟩)
  have hc : ∀ x, 1 - cost C x e ≤ flag (R x) := by
    intro x
    by_cases hr : R x
    · rw [flag_true hr]
      exact sub_le_self _ (cost_nonneg _ _)
    rw [flag_false hr]
    unfold R at hr
    push Not at hr
    obtain ⟨i,_,hi,hxi⟩ := hr
    have hb : x i = true := by simpa using hxi
    have hu := single_le_sum (s := univ) (f := fun j => flag (C e j) * flag (x j = true))
      (fun _ _ => mul_nonneg (flag_nonneg _) (flag_nonneg _)) (mem_univ i)
    rw [flag_true hi,flag_true hb,one_mul] at hu
    exact sub_nonpos.mpr hu
  have ht := P.avg_mono hc
  have hcost : P.avg (fun x => cost C x e) = loadAt P C e := by
    simp only [cost,P.avg_sum,P.avg_const_mul,loadAt]
    exact sum_congr rfl fun j _ => congrArg (_ * ·) (P.marginal j)
  rw [P.avg_sub,P.avg_const,hcost] at ht
  rw [he,div_eq_mul_one_div,mul_comm]
  exact mul_le_mul_of_nonneg_right (show 1 / 2 ≤ P.prob R from by unfold prob; linarith)
    (P.nonneg e)

def force (C : E → E → Prop) (e : E) (x : Sample E) :=
  Bonds.keep (C e) (fun j => decide (j = e)) x

omit [Fintype E] in
theorem force_out {e j : E} (x : Sample E) (hj : ¬ C e j) : force C e x j = x j :=
  keep_of_not _ _ hj

omit [Fintype E] in
theorem force_eq {e : E} {x : Sample E} (h : Retain C x e) : force C e x = x := by
  ext j
  by_cases hj : C e j
  · rw [force,keep_of _ _ hj]
    by_cases he : j = e
    · subst j
      simp [h.1]
    · simp [he,h.2 j he hj]
  · rw [force_out x hj]

omit [Fintype E] in
theorem force_dep {e : E} (x y : Sample E) (h : ∀ i, ¬ C e i → x i = y i) :
    force C e x = force C e y := by
  funext i
  by_cases hi : C e i
  · rw [force,force,keep_of _ _ hi,keep_of _ _ hi]
  · rw [force_out _ hi,force_out _ hi,h i hi]

omit [Fintype E] [DecidableEq E] in
theorem active_dep {e : E} (hc : C e e) (x y : Sample E) (h : ∀ i, C e i → x i = y i) :
    active C x e = active C y e := by
  refine congrArg flag (propext ⟨fun u => ⟨(h e hc).symm.trans u.1,
    fun i hi hi' => (h i hi').symm.trans (u.2 i hi hi')⟩,fun u => ⟨(h e hc).trans u.1,
    fun i hi hi' => (h i hi').trans (u.2 i hi hi')⟩⟩)

/-- Conditioning on the retention of e amounts to forcing the bits in its
closed neighbourhood, with no change to the exterior. -/
theorem conditional (P : Bonds E) {e : E} (hc : C e e) (g : Sample E → ℝ) :
    P.avg (fun x => active C x e * g x) =
    P.avg (fun x => active C x e) * P.avg (fun x => g (force C e x)) := by
  let S := fun _ : Sample E => C e
  have h := P.refresh_avg (S := S) (fun _ _ => rfl)
    (fun z => active C z.1 e * g (force C e z.2))
  have ha (x y : Sample E) : active C (Bonds.keep (S x) x y) e = active C x e :=
    active_dep hc _ _ (fun _ hj => keep_of _ _ hj)
  have hb (x y : Sample E) : force C e (Bonds.keep (S x) y x) = force C e x :=
    force_dep _ _ (fun _ hj => keep_of_not _ _ hj)
  have he (x : Sample E) : active C x e * g (force C e x) = active C x e * g x := by
    by_cases hx : Retain C x e
    · rw [force_eq hx]
    · simp [active,flag_false hx]
  simp only [ha,hb,he,avg_const,avg_const_mul,avg_mul_const] at h
  exact h

theorem cost_away (P : Bonds E) (e : E) (g : Sample E → ℝ) :
    P.avg (fun x => cost C x e * g (force C e x)) =
      loadAt P C e * P.avg (fun x => g (force C e x)) := by
  simp only [cost,loadAt,sum_mul,P.avg_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : C e j
  · have hi := P.independent_bit j (fun x => g (force C e x))
      (fun x y h => congrArg g (force_dep _ _ fun i hi => h i (by rintro rfl; contradiction)))
    simp only [flag_true hj,one_mul,mul_comm (flag (_ = true)),hi,mul_comm (P.p j)]
  · simp [flag_false hj]

end Monitored.Exclusion
