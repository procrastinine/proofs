import Kpz.Fluctuation.Factorization
import Kpz.Fluctuation.Quadratic

/-!
# Overlap of prefixes

An extra spin with prefix length m changes a sum up to k only on
the first min(k,m) sites. The corresponding identity for integrals
makes it possible to take the limit without ordering the endpoints.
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

open MeasureTheory

namespace Pulse

variable {K : ℕ → ℕ} {a : ℝ} {f : ℝ → Mat (Fin d)} {X : Mat (Fin d)}

def profile (l : List (Pulse d L)) (y : ℝ) :=
  (l.map fun p => if y ≤ p.length then p.q else 0).sum

def energy (l : List (Pulse d L)) (X : Mat (Fin d)) (y : ℝ) : ℂ :=
  let Z := X + Complex.I • profile l y
  ntr (Z*Z)/2

omit [NeZero d] in
lemma energy_change (p : Pulse d L) (l : List (Pulse d L)) (X : Mat (Fin d)) :
    energy (p::l) X = fun y => energy l X y +
      (Set.Iic p.length).indicator (energy l (X + Complex.I • p.q) - energy l X) y := by
  funext y
  by_cases hy : y ≤ p.length
  · rw [Set.indicator_of_mem hy,Pi.sub_apply,add_sub_cancel]
    simp [energy,profile,hy,smul_add,add_assoc]
  · rw [Set.indicator_of_notMem hy,add_zero]
    simp [energy,profile,hy]

omit [NeZero d] in
lemma integrable_energy (l : List (Pulse d L)) (X : Mat (Fin d)) (a : ℝ) :
    IntegrableOn (energy l X) (Set.Ioc 0 a) := by
  induction l generalizing X with
  | nil =>
    unfold energy profile
    simp only [List.map_nil,List.sum_nil,smul_zero,add_zero]
    apply integrableOn_const <;> simp
  | cons p l ih =>
    rw [energy_change]
    exact (ih X).add (((ih _).sub (ih _)).indicator measurableSet_Iic)

def exponent (l : List (Pulse d L)) (X : Mat (Fin d)) (a : ℝ) :=
  ∫ y in Set.Ioc 0 a, energy l X y

omit [NeZero d] in
lemma exponent_cons (p : Pulse d L) (l : List (Pulse d L)) (X : Mat (Fin d)) (a : ℝ) :
    exponent (p::l) X a = exponent l X a +
      (exponent l (X+Complex.I • p.q) (min a p.length) - exponent l X (min a p.length)) := by
  have h : Set.Ioc 0 a ∩ Set.Iic p.length = Set.Ioc 0 (min a p.length) := by
    ext y; simp
  unfold exponent
  simp only [energy_change]
  rw [integral_add (integrable_energy _ _ _)
      (((integrable_energy _ _ _).sub (integrable_energy _ _ _)).indicator measurableSet_Iic),
    setIntegral_indicator measurableSet_Iic,h,integral_sub'
      (integrable_energy _ _ _) (integrable_energy _ _ _)]

def siteLog (f : ℝ → Mat (Fin d)) (l : List (Pulse d L)) (N j : ℕ) :=
  Complex.log (ntr (f (N:ℝ)⁻¹ * localProduct l N j))

def totalLog (f : ℝ → Mat (Fin d)) (l : List (Pulse d L)) (K : ℕ → ℕ) (N : ℕ) :=
  ∑ j ∈ range (K N), siteLog f l N j

omit [NeZero d] in
lemma totalLog_cons (p : Pulse d L) (l : List (Pulse d L)) (f : ℝ → Mat (Fin d))
    (K : ℕ → ℕ) (N : ℕ) :
    totalLog f (p::l) K N = totalLog f l K N +
      (totalLog (fun t => f t * expI p.q t) l (fun j => min (K j) (p.M j)) N -
      totalLog f l (fun j => min (K j) (p.M j)) N) := by
  have h : range (min (K N) (p.M N)) = (range (K N)).filter (· < p.M N) := by
    ext j; simp
  unfold totalLog
  rw [h,← sum_sub_distrib,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j < p.M N <;>
    simp [siteLog,localProduct,localAct,hj,Matrix.mul_assoc]

omit [NeZero d] in
lemma shorter (hK : Tendsto (scale K) atTop (𝓝 a)) (p : Pulse d L) :
    Tendsto (scale fun N => min (K N) (p.M N)) atTop (𝓝 (min a p.length)) := by
  refine (hK.min p.scales).congr' (.of_forall fun N => ?_)
  simp [scale,min_div_div_right (sq_nonneg (N:ℝ)),Nat.cast_min]

end Pulse

end Kpz.Fluctuation
