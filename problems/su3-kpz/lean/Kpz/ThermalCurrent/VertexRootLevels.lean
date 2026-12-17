import Kpz.ThermalCurrent.VertexGaps

/-!
# A common grade estimate for physical sites

Several distinct highest weights may have the same grade. What
the large-power comparison needs is an integer grade, a bounded
error in the linear Casimir formula and a step of one on every
edge. These bounds are preserved when a nearby power replaces a
prescribed one.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

variable {L I J : Type} [Fintype L] [Fintype I] [Fintype J]
    {m s t : ℕ} {ω ρ : L → ℝ} {ν : Fin (m+1) → L → ℝ}
    {P : PairSpectrum A V J} {root : J} {B : ℝ}

structure SiteLevels (P : PairSpectrum A V J) (root : J) (t m : ℕ) (B : ℝ) where
  grade : J → ℕ
  top : grade root = 0
  steps : ∀ ⦃i j⦄, P.graph.Adj i j → grade i = grade j + 1 ∨ grade j = grade i + 1
  card : Fintype.card J ≤ m
  bound : ∀ j, grade j ≤ m
  error : ∀ j, |P.x j - (P.x root - (t:ℝ) * grade j)| ≤ B

def PowerSite.levels (q : PowerSite P root t ω ρ ν) :
    SiteLevels P root t (m+1) (PowerSite.radius ρ ν) :=
  ⟨fun j => (q.grade j).val,congrArg Fin.val q.top,q.steps,q.card,
    fun j => (q.grade j).isLt.le,q.deviations⟩

namespace SiteLevels

variable (q : SiteLevels P root t m B)
include q

theorem near {b : ℕ} (hl : t ≤ s) (hu : s ≤ t+b) (j : J) :
    |P.x j - (P.x root - (s:ℝ)*q.grade j)| ≤ B + (b:ℝ)*m := by
  have h : (t:ℝ) ≤ s := by exact_mod_cast hl
  have h' : (s:ℝ) - t ≤ b := sub_le_iff_le_add.mpr (by rw [add_comm]; exact_mod_cast hu)
  have k : (q.grade j:ℝ) ≤ m := by exact_mod_cast q.bound j
  rw [show P.x j - (P.x root - (s:ℝ)*q.grade j) =
    (P.x j - (P.x root - (t:ℝ)*q.grade j)) + ((s:ℝ)-t)*q.grade j by ring]
  refine (abs_add_le ..).trans (add_le_add (q.error j) ?_)
  rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr h) (Nat.cast_nonneg _))]
  gcongr

theorem edge ⦃i j : J⦄ (e : P.graph.Adj i j) :
    abs (|P.x i - P.x j| - t) ≤ 2*B := by
  have oneWay (i j : J) (hs : q.grade i = q.grade j + 1) :
      abs (|P.x i - P.x j| - t) ≤ 2*B := by
    have hi := q.error i
    rw [hs,Nat.cast_add,Nat.cast_one] at hi
    have hh := abs_sub _ _ |>.trans (add_le_add hi (q.error j))
    rw [show P.x i - (P.x root - (t:ℝ)*(q.grade j+1)) -
      (P.x j - (P.x root - (t:ℝ)*q.grade j)) = (P.x i - P.x j) - -(t:ℝ) by ring,
      ← two_mul] at hh
    simpa only [abs_neg,abs_of_nonneg (Nat.cast_nonneg t : (0:ℝ) ≤ t)] using
      (abs_abs_sub_abs_le _ _).trans hh
  rcases q.steps e with hi | hj
  · exact oneWay i j hi
  rw [abs_sub_comm (P.x i)]
  exact oneWay j i hj

end SiteLevels
end Kpz.ThermalCurrent
