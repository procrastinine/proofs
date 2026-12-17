import Kpz.YangianCorrected.AuxiliaryProduct

/-!
# A single doublet with spectators

The first-order shift represented by a swap becomes the difference of
two spin operators on the permutation-invariant subspace.
-/

noncomputable section
namespace Kpz.Yangian.Corrected.Symmetric

open PowerSeries Fundamental Kpz.Lax

variable {s : ℕ} {A B : Type} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
variable {q j : Triple A} {M : ℕ → Block A}


open Fundamental.Braid Finset
namespace Slots
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R : Slots A B s}

def point (R : Slots A B s) (i : Fin s) := R.put i ∘ T

def baseSpin (R : Slots A B s) (q : Triple A) := R.physical ∘ q

def displacement (R : Slots A B s) (i : Fin s) :=
  ((-2:ℂ)*label i) • R.point i

lemma point_apart (R : Slots A B s) (i : Fin s) (q : Triple A) :
    Apart (R.baseSpin q) (R.point i) := by
  intro a b
  have ht : (R.U i).Comm (R.physical (q a)) := R.commute i (q a)
  simp only [point,baseSpin,Function.comp_apply,Ring.lie_def,R.put_T]
  cases b <;> simp [ht _ _,mul_sub,sub_mul]

lemma off (R : Slots A B s) {i k : Fin s} (hi : i ≠ k) (c : ℂ)
    (M : ℕ → Block A) : Stable (R.point k) (R.factor M i c) :=
  fun a => substitute_relation (fun n => (R.separate_T (M n) hi a).eq) _ _

lemma factor_runs (R : Slots A B s) (hm : Solution q j M) (hs : 0 < s) (i : Fin s) :
    Runs (R.point i) (R.displacement i) (R.baseSpin q) (R.baseSpin j)
      (slope s) (R.factor M i (label i)) := by
  have ht := map_line (doublet_runs hm hs (label i)) (R.put i)
  have hf (x : Triple A) : R.put i ∘ lift x = R.baseSpin x :=
    funext fun _ => slot_scalar _
  have hk : R.put i ∘ (((-2:ℂ)*label i) • T) = R.displacement i := by
    funext a
    simp [displacement,point]
  rw [← substitute_map,hf,hf,hk] at ht
  exact ht

lemma pair_spin (R : Slots A B s) {i k : Fin s} (hi : i ≠ k) (a : Axis) :
    twist (R.point k) (R.point i) a = ⁅R.point k a,R.swap i k⁆ := by
  let g := pairSlots (R.commute i) (R.commute k) (R.separate i k hi)
  have e : g ∘ T = R.point k := by
    funext b
    change g (T b) = atSlot R.physical (R.U k) (R.commute k) (T b)
    rw [← pair_other (hu:=R.commute i) (R.separate i k hi),other,map_T]
  have f : g ∘ lift T = R.point i := funext fun _ => pair_first (R.separate i k hi) _
  have ht := congrArg g (swap_cross (A:=A) a)
  change _ = (g ∘ twist T (lift T)) a at ht
  rw [retwist,e,f] at ht
  rw [← ht,Ring.lie_def,Ring.lie_def,map_sub,map_mul,map_mul,
    show g (Fundamental.swap (A:=A)) = R.swap i k from pair_swap (R.separate i k hi),
    show g (T a) = R.point k a from congrFun e a]

lemma Projects.point_twist {E : B} (h : R.Projects E) {i k : Fin s}
    (hi : i ≠ k) (a : Axis) :
    twist (R.point k) (R.point i) a * E = (R.point k a - R.point i a) * E := by
  rw [R.pair_spin hi,Ring.lie_def,sub_mul,sub_mul,mul_assoc,(h.ends i k hi).2,
    show R.swap i k * R.point k a = R.point i a * R.swap i k from R.put_swap hi _,
    mul_assoc,(h.ends i k hi).2]

end Slots
end Kpz.Yangian.Corrected.Symmetric

