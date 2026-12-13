module

public import Monitored.Bonds
public import Mathlib.Tactic.Linarith

/-!
# Integrating out a sequence of independent bits
-/

@[expose] public section
noncomputable section

open Finset Real

namespace Monitored.Clock

open Bonds

variable {I : Type*} [Fintype I] [DecidableEq I] (P : Bonds I)

abbrev Obs (I : Type*) := Sample I → ℝ

def integrate (e : I) (f : Obs I) (x : Sample I) :=
  P.avg (fun y => f (keep (· ≠ e) x y))

def Local (S : Set I) (f : Obs I) : Prop :=
  ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y

@[simp]
theorem integrate_const (e : I) (r : ℝ) : integrate P e (fun _ => r) = fun _ => r :=
  funext fun _ => avg_const P _

theorem integrate_linear (e : I) (f g : Obs I) (a b : ℝ) :
    integrate P e (fun x => a * f x + b * g x) =
      fun x => a * integrate P e f x + b * integrate P e g x := by
  ext x
  simp only [integrate,avg_add,avg_const_mul]

theorem integrate_sub (e : I) (f g : Obs I) :
    integrate P e (fun x => f x - g x) =
      fun x => integrate P e f x - integrate P e g x := by
  ext x
  simp only [integrate,avg_sub]

theorem integrate_add (e : I) (f g : Obs I) :
    integrate P e (fun x => f x + g x) =
      fun x => integrate P e f x + integrate P e g x := by
  ext x
  simp only [integrate,avg_add]

theorem integrate_scale (e : I) (a : ℝ) (f : Obs I) :
    integrate P e (fun x => a * f x) = fun x => a * integrate P e f x := by
  ext x
  simp only [integrate,avg_const_mul]

theorem integrate_sum {E : Type*} [Fintype E] (e : I) (f : E → Obs I) :
    integrate P e (fun x => ∑ j, f j x) = fun x => ∑ j, integrate P e (f j) x := by
  ext x
  simp only [integrate,avg_sum]

theorem Local.project {S : Set I} {f : Obs I} (h : Local S f) (e : I) :
    Local S (integrate P e f) := by
  intro x y he
  unfold Clock.integrate
  apply congrArg (P.avg)
  funext z
  exact h _ _ fun i hi => by by_cases hn : i ≠ e <;> simp [keep,hn,he i hi]

theorem Local.fixed {S : Set I} {f : Obs I} (h : Local S f) {e : I} (he : e ∉ S) :
    integrate P e f = f := by
  ext x
  have hh (y : Sample I) : f (keep (· ≠ e) x y) = f x :=
    h _ _ (fun _ hi => keep_of _ _ (fun hu => he (hu ▸ hi)))
  simp [integrate,hh]

theorem integrate_mul {S : Set I} {f : Obs I} (h : Local S f) {e : I}
    (he : e ∉ S) (g : Obs I) :
    integrate P e (fun x => f x * g x) = fun x => f x * integrate P e g x := by
  ext x
  have hh (y : Sample I) : f (keep (· ≠ e) x y) = f x :=
    h _ _ (fun _ hi => keep_of _ _ (fun hu => he (hu ▸ hi)))
  simp only [integrate,hh,avg_const_mul]

theorem integrate_idem (e : I) (f : Obs I) :
    integrate P e (integrate P e f) = integrate P e f := by
  ext x
  have hh (y z : Sample I) :
      keep (· ≠ e) (keep (· ≠ e) x y) z = keep (· ≠ e) x z := by
    funext i
    by_cases hi : i = e <;> simp [keep, hi]
  simp [integrate,hh]

theorem integrate_symm (e : I) (f g : Obs I) :
    P.avg (fun x => integrate P e f x * g x) =
      P.avg (fun x => f x * integrate P e g x) := by
  let S := fun _ : Sample I => fun i => i ≠ e
  have h := P.refresh_avg (S := S) (fun _ _ => rfl)
    (fun z => f z.1 * g (keep (· ≠ e) z.1 z.2))
  have h₂ (x y : Sample I) :
      keep (· ≠ e) (refresh S (x,y)).1 (refresh S (x,y)).2 = x := by
    funext i
    by_cases hi : i = e <;> simp [S,keep,hi]
  simp only [h₂,avg_const_mul,avg_mul_const] at h
  exact h

theorem integrate_avg (e : I) (f : Obs I) :
    P.avg (integrate P e f) = P.avg f := by
  simpa using integrate_symm P e f (fun _ => 1)

theorem Local.erase {S : Set I} {f : Obs I} (h : Local S f) (e : I) :
    Local (S \ {e}) (integrate P e f) := by
  intro x y he
  unfold integrate
  apply congrArg (P.avg)
  funext z
  apply h
  intro i hi
  by_cases hn : i = e
  · simp [keep,hn]
  simp only [keep,ite_eq_left hn,he i ⟨hi,hn⟩]

def eraseAll (s : List I) (f : Obs I) : Obs I := s.foldl (fun g i => integrate P i g) f

theorem eraseAll_avg (s : List I) (f : Obs I) : P.avg (eraseAll P s f) = P.avg f := by
  induction s generalizing f with
  | nil => rfl
  | cons e l ih => exact (ih (integrate P e f)).trans (integrate_avg P e f)

theorem eraseAll_local {S : Set I} {f : Obs I} (h : Local S f) (s : List I) :
    Local (S \ {i | i ∈ s}) (eraseAll P s f) := by
  induction s generalizing S f with
  | nil => simpa [eraseAll] using h
  | cons e l ih =>
    have he : S \ {i | i ∈ e :: l} = (S \ {e}) \ {i | i ∈ l} := by
      ext i
      simp
      tauto
    rw [he]
    exact ih (h.erase _ _)

theorem eraseAll_eq (s : List I) (hs : ∀ i, i ∈ s) (f : Obs I) :
    eraseAll P s f = fun _ => P.avg f := by
  have h := eraseAll_local P (S := Set.univ) (f := f)
    (fun x y h => congrArg f (funext fun i => h i trivial)) s
  ext x
  calc
    _ = P.avg (fun _ => eraseAll P s f x) := (P.avg_const _).symm
    _ = P.avg (eraseAll P s f) := congrArg P.avg (funext fun _ =>
      h x _ fun i hi => False.elim (hi.2 (hs i)))
    _ = _ := eraseAll_avg _ _ _

end Monitored.Clock
