module

public import Monitored.ProductMean

/-!
# Local corrections for updates that preserve equilibrium only in combination
-/

@[expose] public section
noncomputable section

open Finset Real

namespace Monitored.Clock

open Bonds

variable {I : Type*} [Fintype I] [DecidableEq I] (P : Bonds I)

def correction (e : I) (b f : Obs I) (x : Sample I) :=
  (b x * f x + integrate P e (fun y => b y * f y) x - b x * integrate P e f x) / 2

theorem correction_zero (e : I) (f : Obs I) : correction P e (fun _ => 0) f = fun _ => 0 := by
  ext
  simp [correction]

theorem correction_right (e : I) {b : Obs I} (hb : integrate P e b = fun _ => 0) :
    correction P e b (fun _ => 1) = fun _ => 0 := by
  ext
  simp [correction,hb]

theorem correction_left (e : I) {b : Obs I} (hb : integrate P e b = fun _ => 0) (f : Obs I) :
    P.avg (correction P e b f) = P.avg (fun x => b x * f x) := by
  have h := integrate_symm P e b f
  simp only [hb,zero_mul,avg_const] at h
  have he : P.avg (fun x => integrate P e (fun y => b y * f y) x) =
      P.avg (fun x => b x * f x) := integrate_avg _ _ _
  unfold correction
  simp only [div_eq_mul_inv,avg_mul_const,avg_sub,avg_add,he,← h]
  ring

theorem correction_square (e : I) (b f : Obs I) :
    P.avg (fun x => f x * correction P e b f x) =
      P.avg (fun x => b x * f x ^ 2) / 2 := by
  have h : P.avg (fun x => f x * integrate P e (fun y => b y * f y) x) =
      P.avg (fun x => b x * f x * integrate P e f x) := by
    simp_rw [mul_comm (f _) (integrate _ _ _ _)]
    exact integrate_symm P e (fun x => b x * f x) f
  simp only [correction,← mul_div_assoc,mul_sub,mul_add]
  simp only [div_eq_mul_inv,avg_mul_const,avg_sub,
    avg_add,h]
  have he (x) : f x * (b x * integrate P e f x) = b x * f x * integrate P e f x := by ring
  have he' (x) : f x * (b x * f x) = b x * f x ^ 2 := by ring
  simp only [he,he',add_sub_cancel_right]

theorem correction_linear (e : I) (b f g : Obs I) (a c : ℝ) :
    correction P e b (fun x => a * f x + c * g x) =
      fun x => a * correction P e b f x + c * correction P e b g x := by
  have h (x) : b x * (a * f x + c * g x) = a * (b x * f x) + c * (b x * g x) := by ring
  ext x
  simp only [correction,h,integrate_linear]
  ring

theorem correction_sum {E : Type*} [Fintype E] (e : I) (b : E → Obs I) (f : Obs I) :
    correction P e (fun x => ∑ j, b j x) f = fun x => ∑ j, correction P e (b j) f x := by
  ext
  simp only [correction,sum_mul,integrate_sum,div_eq_mul_inv]
  conv_rhs => rw [← sum_mul, sum_sub_distrib, sum_add_distrib]

theorem correction_pull {S : Set I} {u : Obs I} (h : Local S u)
    {e : I} (he : e ∉ S) (b f : Obs I) :
    correction P e b (fun x => u x * f x) = fun x => u x * correction P e b f x := by
  have h' (x) : b x * (u x * f x) = u x * (b x * f x) := by ring
  ext
  simp only [correction,h',integrate_mul P h he]
  ring

def adjust : List I → Obs I → Obs I → Obs I
  | [], _, _ => fun _ => 0
  | e :: l, b, f => fun x =>
    correction P e (fun y => b y - integrate P e b y) f x + adjust l (integrate P e b) f x

theorem adjust_zero (s : List I) (f : Obs I) : adjust P s (fun _ => 0) f = fun _ => 0 := by
  induction s with
  | nil => rfl
  | cons e l ih => simp [adjust,ih,correction_zero]

theorem adjust_sum {E : Type*} [Fintype E] (s : List I) (b : E → Obs I) (f : Obs I) :
    adjust P s (fun x => ∑ j, b j x) f = fun x => ∑ j, adjust P s (b j) f x := by
  induction s generalizing b with
  | nil => simp [adjust]
  | cons e l ih =>
    simp only [adjust,integrate_sum,ih,sum_add_distrib]
    simp only [← sum_sub_distrib,correction_sum]

theorem adjust_linear (s : List I) (b f g : Obs I) (a c : ℝ) :
    adjust P s b (fun x => a * f x + c * g x) =
      fun x => a * adjust P s b f x + c * adjust P s b g x := by
  induction s generalizing b with
  | nil => simp [adjust]
  | cons e l ih =>
    ext
    simp only [adjust,ih,correction_linear]
    ring

theorem adjust_right (s : List I) (b : Obs I) :
    adjust P s b (fun _ => 1) = fun _ => 0 := by
  induction s generalizing b with
  | nil => rfl
  | cons e l ih =>
    have he : integrate P e (fun y => b y - integrate P e b y) = fun _ => 0 := by
      simp [integrate_sub,integrate_idem]
    simp [adjust,ih,correction_right P e he]

theorem adjust_left (s : List I) (b f : Obs I) :
    P.avg (adjust P s b f) = P.avg (fun x => b x * f x) -
      P.avg (fun x => eraseAll P s b x * f x) := by
  induction s generalizing b with
  | nil => simp [adjust,eraseAll]
  | cons e l ih =>
    have he : integrate P e (fun y => b y - integrate P e b y) = fun _ => 0 := by
      simp [integrate_sub,integrate_idem]
    rw [adjust,P.avg_add,ih]
    have ht : eraseAll P (e :: l) b = eraseAll P l (integrate P e b) := rfl
    rw [ht,correction_left P e he]
    simp only [sub_mul,P.avg_sub]
    ring

theorem adjust_square (s : List I) (b f : Obs I) :
    P.avg (fun x => f x * adjust P s b f x) =
      (P.avg (fun x => b x * f x ^ 2) -
       P.avg (fun x => eraseAll P s b x * f x ^ 2)) / 2 := by
  induction s generalizing b with
  | nil => simp [adjust,eraseAll]
  | cons e l ih =>
    have ht : eraseAll P (e :: l) b = eraseAll P l (integrate P e b) := rfl
    simp only [adjust,mul_add,avg_add,correction_square,ih,ht,sub_mul,avg_sub]
    ring

theorem adjust_pull {S : Set I} {u b : Obs I} (h : Local Sᶜ u) (hb : Local S b)
    (s : List I) (f : Obs I) :
    adjust P s b (fun x => u x * f x) = fun x => u x * adjust P s b f x := by
  induction s generalizing b with
  | nil => simp [adjust]
  | cons e l ih =>
    have h₁ := ih (hb.project P e)
    by_cases he : e ∈ S
    · simp only [adjust,h₁,correction_pull P h (show e ∉ Sᶜ from fun h' => h' he),mul_add]
    · simp [adjust,ih hb,hb.fixed P he,correction_zero]

end Monitored.Clock
