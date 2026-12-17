import Kpz.ThermalDefect.ExchangePair

/-!
# Reflection and positivity of the exchange factors

The gap condition on each scalar factor fixes the sign throughout
the interior. At the upper edge a factor vanishes exactly at gap two.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter
open scoped Matrix.Norms.Operator ContDiff Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalDefect

variable {d n : ℕ} [NeZero d] {ι κ μ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]
  {X : Term ι d} {Y : Term κ d} {Z : Term μ d}

open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy
variable {N m : ℕ} [NeZero m] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
    {Q : RationalSquare V} {c : Flows}

variable {F : ℝ → Term ι d} {H : ℝ → Term κ d}

open Kpz.Profile.Cut.Jet

variable {U : ℂ → Term ι d} {D : ℂ → Term κ d} {w : ℂ}

open Kpz.ThermalState.Fusion
variable {I J : Type*} [Fintype I] [Fintype J] {A : LaxFamily.Rep G ι}
    {P : PairSpectrum A V J} {C : Coordinates J I}


namespace Channel

variable {J' I' : Type*} [Fintype J'] [Fintype I']
    {S : PairSpectrum A A J'} {C' : Coordinates J' I'}

lemma reflected_factor {z : ℂ} (hz : RegularPoint z) {k : ℤ} (hk : 2 ≤ k) :
    star (rationalPhase (-(k:ℝ)) z) * rationalPhase (-(k:ℝ)) (star z) = 1 := by
  have hs : RegularPoint (star z) := by
    simpa [RegularPoint, Strip.inside, Complex.star_def] using hz
  obtain ⟨h₁,h₂⟩ := hs.nonzero hk
  have ht : star tip = -tip := by simp [tip, neg_div]
  rw [phase_negative]
  simp only [star_div₀, star_sub, star_add]
  rw [star_mul, star_intCast,ht, mul_comm (k:ℂ),neg_mul,sub_neg_eq_add,← sub_eq_add_neg]
  field_simp

omit [Fintype J] in
lemma reflected_label (h : Phases C) (hz : RegularPoint w) (j : J) :
    star (rawComplex C w j) * rawComplex C (star w) j = 1 := by
  rw [rawComplex, rawComplex, Complex.star_def, map_prod, ← prod_mul_distrib]
  refine prod_eq_one fun i _ => ?_
  rw [map_prod, ← prod_mul_distrib]
  refine prod_eq_one fun n hn => ?_
  obtain ⟨k,hk,he⟩ := h j i n (mem_range.mp hn)
  rw [he]
  exact reflected_factor hz hk

omit [NeZero d] in
theorem reflected (P : PairSpectrum A V J) (h : Phases C) (hz : RegularPoint w) :
    (spectralGate P C w)ᴴ * spectralGate P C (star w) = 1 := by
  unfold spectralGate
  rw [P.op_star,P.op_mul]
  simp only [reflected_label h hz,P.op_const, one_smul]

lemma value_at {k : ℤ} (hk : 2 ≤ k) {y : ℝ} (hy : 0 ≤ y) :
    rationalPhase (-(k:ℝ)) 0 * rationalPhase (-(k:ℝ)) (2*(y*Complex.I)) =
      (((k:ℝ)-4*y)/((k:ℝ)+4*y) : ℝ) := by
  have hk' : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have h₁ : (k:ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have h₂ : (k:ℂ)+4*y ≠ 0 := by exact_mod_cast (show (k:ℝ)+4*y ≠ 0 by linarith)
  have h₃ : 2*((y:ℂ)*Complex.I) + tip*k = tip*((k:ℂ)+4*y) := by unfold tip; ring
  have ht : tip ≠ 0 := by simp [tip]
  simp only [phase_negative, zero_sub, zero_add, h₃]
  push_cast
  field_simp
  unfold tip
  ring

lemma all_positive {α : Type*} (s : Finset α) {f : α → ℂ}
    (h : ∀ a ∈ s, Positive (f a)) : Positive (∏ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert a s ha ih =>
    rw [prod_insert ha]
    exact (h a (mem_insert_self _ _)).mul (ih fun x hx => h x (mem_insert_of_mem hx))

omit [Fintype J] in
lemma metric_label (h : Phases C) {y : ℝ} (hy : 0 ≤ y) (hy' : y < 1/2) (j : J) :
    Positive (rawComplex C 0 j * rawComplex C (2*(y*Complex.I)) j) := by
  rw [rawComplex,rawComplex,← prod_mul_distrib]
  refine all_positive _ fun i _ => ?_
  rw [← prod_mul_distrib]
  refine all_positive _ fun n hn => ?_
  obtain ⟨k,hk,he⟩ := h j i n (mem_range.mp hn)
  have hk' : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  rw [he,value_at hk hy]
  exact ⟨_,div_pos (by linarith) (by linarith), rfl⟩

/-- The weighted exchange has a square root and an inverse, both
diagonal in the auxiliary channels. -/
theorem metric (hc : Phases C') (hs : spectralGate S C' 0 = swapM)
    {y : ℝ} (hy : 0 ≤ y) (hy' : y < 1/2) :
    ∃ L D : Mat (ι × ι), L*D = 1 ∧ D*L = 1 ∧
      Lᴴ*L = swapM * spectralGate S C' (2*(y*Complex.I)) := by
  choose a ha he using metric_label hc hy hy'
  let b : J' → ℂ := fun j => (Real.sqrt (a j) : ℂ)
  have hb (j) : b j ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (ha j)).ne'
  have hb' (j) : star (b j) * b j = (a j:ℂ) := by
    simp [b,← Complex.ofReal_mul,Real.mul_self_sqrt (ha j).le]
  refine ⟨S.op b,S.op (fun j => (b j)⁻¹), ?_,?_,?_⟩
  · rw [S.op_mul]
    simp only [mul_inv_cancel₀ (hb _),S.op_const,one_smul]
  · rw [S.op_mul]
    simp only [inv_mul_cancel₀ (hb _),S.op_const,one_smul]
  · rw [← hs, S.op_star, S.op_mul, spectralGate, spectralGate, S.op_mul]
    exact congrArg S.op (funext fun j => (hb' j).trans (he j).symm)

end Channel
end Kpz.ThermalDefect
