import Kpz.YangianCorrected.TwoEnds

/-!
# End shifts through the fundamental series

All operations in the coefficient recurrence respect the end
derivation, including the determinant normalization.
-/
noncomputable section
namespace Kpz.Yangian.Corrected
open Finset

variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A]
  [NormedRing B] [NormedAlgebra ℂ B]

namespace Fundamental
open Axis Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

def EndPair (H : A) (X Y : ℂ → Block A) : Prop :=
  ∀ i k, TwoEnds H (fun z => X z i k) (fun z => Y z i k)

namespace EndPair
variable {H : A} {X Y U V : ℂ → Block A}

lemma fixed {A₀ : Block A} (h : Commute (scalar H) A₀) :
    EndPair H (fun _ => A₀) (fun _ => A₀) := by
  intro i k
  have he := congrArg (fun R : Block A => R i k) h.eq
  simp only [scalar_mul,mul_scalar] at he
  exact TwoEnds.fixed he

lemma add (a : EndPair H X Y) (b : EndPair H U V) :
    EndPair H (fun z => X z + U z) (fun z => Y z + V z) :=
  fun i k => (a i k).add (b i k)

lemma sub (a : EndPair H X Y) (b : EndPair H U V) :
    EndPair H (fun z => X z - U z) (fun z => Y z - V z) :=
  fun i k => (a i k).sub (b i k)

lemma mul (a : EndPair H X Y) (b : EndPair H U V) :
    EndPair H (fun z => X z * U z) (fun z => Y z * V z) := by
  intro i k
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  exact ((a i 0).mul (b 0 k)).add ((a i 1).mul (b 1 k))

lemma smul (a : EndPair H X Y) (c : ℂ) :
    EndPair H (fun z => c • X z) (fun z => c • Y z) :=
  fun i k => (a i k).smul _

lemma sum {ι : Type*} {F G : ℂ → ι → Block A} {s : Finset ι}
    (h : ∀ i ∈ s, EndPair H (fun z => F z i) (fun z => G z i)) :
    EndPair H (fun z => ∑ i ∈ s, F z i) (fun z => ∑ i ∈ s, G z i) := by
  intro i k
  simp only [Matrix.sum_apply]
  exact TwoEnds.sum (fun j hj => h j hj i k)

lemma scalar_block {f g : ℂ → A} (a : TwoEnds H f g) :
    EndPair H (fun z => scalar (f z)) (fun z => scalar (g z)) := by
  intro i k
  fin_cases i <;> fin_cases k <;> simp [scalar,a,TwoEnds.zero]

lemma adj (a : EndPair H X Y) :
    EndPair H (fun z => sharp (X z)) (fun z => sharp (Y z)) :=
  (scalar_block ((a 0 0).add (a 1 1))).sub a

variable {M N : ℂ → ℕ → Block A}

lemma translated (h : ∀ i, EndPair H (fun z => M z i) (fun z => N z i))
    (c : ℂ) (k : ℕ) : EndPair H (fun z => shift c (M z) k) (fun z => shift c (N z) k) := by
  cases k with
  | zero => exact h _
  | succ n =>
    simp only [shift]
    exact sum (fun i _ => (h (i+1)).smul _)

lemma det (h : ∀ i, EndPair H (fun z => M z i) (fun z => N z i))
    (n : ℕ) : EndPair H (fun z => determinant (M z) n) (fun z => determinant (N z) n) := by
  simp only [determinant,convolution,dual]
  exact sum (fun i _ => (h i).mul (translated h _ _).adj)

variable {q : Triple A} {j l : ℂ → Triple A}

lemma fix_trace {R S : ℂ → Triple (Block A)}
    (h : ∀ a, EndPair H (fun z => R z a) (fun z => S z a)) :
    EndPair H (fun z => correction (R z)) (fun z => correction (S z)) := by
  intro i k
  have hv := ((h e 0 1).sub (h Axis.h 0 0)).smul (2:ℂ)⁻¹
  fin_cases i <;> fin_cases k <;> simp only [correction,charge] <;>
    first | exact hv | exact h f 0 0 | exact (h e 0 0).neg | exact hv.neg

lemma residual_block (hq : ∀ a, Commute H (q a))
    (hj : ∀ a, TwoEnds H (fun z => j z a) (fun z => l z a))
    (hx : EndPair H X Y) (a : Axis) :
    EndPair H (fun z => error q (j z) 0 (X z) a) (fun z => error q (l z) 0 (Y z) a) := by
  have ht : Commute (scalar H) (twist T (lift q) a) := by
    have hv := (scalar_actions (j:=(0:Triple A)) (l:=0)
      (fun i => (hq i).eq) (fun i => by simp) a).1
    simp only [plus,Pi.add_apply,lift,Pi.zero_apply,scalar_zero,zero_add] at hv
    exact hv
  have hu := scalar_block (hj a)
  have hw := fixed ht
  simp only [error,solved,Pi.add_apply,applyPair,mul_zero,zero_mul,sub_self,zero_add]
  exact ((hu.add hw).mul hx).sub (hx.mul (hu.sub hw))

lemma partial_series (hq : ∀ a, Commute H (q a))
    (hj : ∀ a, TwoEnds H (fun z => j z a) (fun z => l z a))
    (n i : ℕ) : EndPair H (fun z => partialSeries q (j z) n i)
      (fun z => partialSeries q (l z) n i) := by
  induction n generalizing i with
  | zero =>
    apply fixed
    cases i
    · exact Commute.one_right _
    · exact Commute.zero_right _
  | succ n ih =>
    by_cases hi : i = n+1
    · subst i
      simp only [partialSeries,Function.update_self,step]
      exact (fix_trace (residual_block hq hj (ih n))).sub ((det ih _).smul _)
    · simp only [partialSeries,Function.update_of_ne hi]
      exact ih i

lemma coefficients (hq : ∀ a, Commute H (q a))
    (hj : ∀ a, TwoEnds H (fun z => j z a) (fun z => l z a))
    (n : ℕ) : EndPair H (fun z => series q (j z) n) (fun z => series q (l z) n) :=
  partial_series hq hj n n

end EndPair
end Fundamental
end Kpz.Yangian.Corrected

