import Kpz.ThermalCurrent.VertexGradeFamily
import Kpz.Yangian.Cominuscule

/-!
# Physical sites in a cominuscule family

When the Levi constituents have distinct grades, the small fixed
list of their highest weights determines the spectrum on the
product with a large auxiliary spin. The offset in the pair
Casimir is arbitrary. Only differences will be needed.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Filter Kpz.ThermalRegister Kpz.ThermalVertex

variable {L I J : Type} [Fintype L] [Fintype I] [Fintype J]
    {m s t : ℕ} {ω ρ : L → ℝ} {ν : Fin (m+1) → L → ℝ}
    {P : PairSpectrum A V J} {root : J}

/-- Casimir in the normalization where the squared length of a
long root is two. -/
def rootCasimir (ρ μ : L → ℝ) : ℝ := μ ⬝ᵥ μ + 2 * (ρ ⬝ᵥ μ)

theorem rootCasimir_translate (ρ ω ν : L → ℝ) (s : ℝ) :
    rootCasimir ρ (s • ω + ν) =
      rootCasimir ρ (s • ω) + 2*s*(ω ⬝ᵥ ν) + rootCasimir ρ ν := by
  simp only [rootCasimir,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,dotProduct_comm ν ω]
  ring

/-- Stable decomposition of the product, allowing a subset of the
Levi weights at each width. -/
structure PowerSite (P : PairSpectrum A V J) (root : J) (s : ℕ)
    (ω ρ : L → ℝ) (ν : Fin (m+1) → L → ℝ) where
  grade : J ↪ Fin (m+1)
  top : grade root = 0
  labels : ∀ i, ω ⬝ᵥ (ν 0 - ν i) = (i.val : ℝ)
  offset : ℝ
  casimir : ∀ j, P.x j = (rootCasimir ρ ((s:ℝ) • ω + ν (grade j)) - offset) / 2
  selection : ∀ ⦃i j⦄, P.graph.Adj i j → |ω ⬝ᵥ (ν (grade i) - ν (grade j))| ≤ 1

namespace PowerSite

def shift (ρ : L → ℝ) (ν : Fin (m+1) → L → ℝ) (i : Fin (m+1)) :=
  (rootCasimir ρ (ν i) - rootCasimir ρ (ν 0)) / 2

def radius (ρ : L → ℝ) (ν : Fin (m+1) → L → ℝ) := ∑ i, |shift ρ ν i|

theorem radius_nonneg (ρ : L → ℝ) (ν : Fin (m+1) → L → ℝ) : 0 ≤ radius ρ ν :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem shift_le (ρ : L → ℝ) (ν : Fin (m+1) → L → ℝ) (j : Fin (m+1)) :
    |shift ρ ν j| ≤ radius ρ ν :=
  Finset.single_le_sum (f:=fun i => |shift ρ ν i|) (fun _ _ => abs_nonneg _) (mem_univ _)

variable (D : PowerSite P root s ω ρ ν)
include D

theorem card : Fintype.card J ≤ m+1 := by
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective D.grade D.grade.injective

theorem steps ⦃i j : J⦄ (e : P.graph.Adj i j) :
    (D.grade i).val = (D.grade j).val+1 ∨ (D.grade j).val = (D.grade i).val+1 := by
  have hx := D.selection e
  have hi := D.labels (D.grade i)
  have hj := D.labels (D.grade j)
  rw [dotProduct_sub] at hx hi hj
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  have ha : (D.grade i).val ≤ (D.grade j).val+1 := by
    exact_mod_cast (show ((D.grade i).val:ℝ) ≤ (D.grade j).val+1 by linarith)
  have hb : (D.grade j).val ≤ (D.grade i).val+1 := by
    exact_mod_cast (show ((D.grade j).val:ℝ) ≤ (D.grade i).val+1 by linarith)
  have hc := Fin.val_ne_of_ne (D.grade.injective.ne e.ne)
  omega

theorem eigen (j : J) :
    P.x j = P.x root - (s:ℝ)*(D.grade j).val + shift ρ ν (D.grade j) := by
  have hh := D.labels (D.grade j)
  rw [dotProduct_sub] at hh
  rw [D.casimir,D.casimir,D.top,rootCasimir_translate,rootCasimir_translate,shift,← hh]
  ring

theorem deviations (j : J) :
    |P.x j - (P.x root - (s:ℝ)*(D.grade j).val)| ≤ radius ρ ν := by
  rw [D.eigen j,add_sub_cancel_left]
  exact shift_le _ _ _

theorem distance (i j : J) :
    abs (|P.x i - P.x j| - (s:ℝ) * |((D.grade i).val:ℝ) - (D.grade j).val|) ≤
      2 * radius ρ ν := by
  have he : (s:ℝ) * |((D.grade i).val:ℝ) - (D.grade j).val| =
      |(s:ℝ) * (((D.grade j).val:ℝ) - (D.grade i).val)| := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg s : 0 ≤ (s:ℝ)),abs_sub_comm]
  rw [he]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [D.eigen i,D.eigen j,show P.x root - (s:ℝ) * (D.grade i).val + shift ρ ν (D.grade i) -
      (P.x root - (s:ℝ) * (D.grade j).val + shift ρ ν (D.grade j)) -
      (s:ℝ) * ((D.grade j).val - ((D.grade i).val:ℝ)) =
      shift ρ ν (D.grade i) - shift ρ ν (D.grade j) by ring,two_mul]
  exact (abs_sub _ _).trans (add_le_add (shift_le _ _ _) (shift_le _ _ _))

theorem edge ⦃i j : J⦄ (e : P.graph.Adj i j) :
    abs (|P.x i - P.x j| - s) ≤ 2 * radius ρ ν := by
  have hx := D.distance i j
  have he : |((D.grade i).val:ℝ) - (D.grade j).val| = 1 := by
    rcases D.steps e with h|h
    · rw [h,Nat.cast_add,Nat.cast_one,add_sub_cancel_left,abs_one]
    rw [abs_sub_comm,h,Nat.cast_add,Nat.cast_one,add_sub_cancel_left,abs_one]
  rwa [he,mul_one] at hx

theorem separation (hs : 4 * radius ρ ν ≤ s) ⦃i j : J⦄ (hne : i ≠ j) :
    (s:ℝ)/2 ≤ |P.x i - P.x j| := by
  have he : 1 ≤ |((D.grade i).val:ℝ) - (D.grade j).val| := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne (D.grade.injective.ne hne)) with h|h
    · have hh : ((D.grade i).val:ℝ)+1 ≤ (D.grade j).val := by exact_mod_cast h
      exact le_trans (by linarith) (neg_le_abs _)
    have hh : ((D.grade j).val:ℝ)+1 ≤ (D.grade i).val := by exact_mod_cast h
    exact le_trans (by linarith) (le_abs_self _)
  linarith only [hs,(abs_le.mp (D.distance i j)).1,le_mul_of_one_le_right
    (Nat.cast_nonneg s : (0:ℝ) ≤ s) he]

end PowerSite
end Kpz.ThermalCurrent
