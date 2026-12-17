import Kpz.ThermalRegister.SpinColumn

/-!
# Quantitative separation of opposite bands

A lower bound by the squared degree on the negative grade gives
a lower bound on the opposite-band overlap, uniformly in the
register sector. The only errors are the width times explicit
constants, whereas the squared mean degree grows quadratically
for macroscopic input Casimirs.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister

open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
  (A : Rep S.𝔤 α)

variable {A} {Sec : LaxData.Sectors A.T}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {U : Matrix (α × ι) (α × ι) ℂ} {P : Matrix ι ι ℂ}

namespace Casimir

variable {e : Fin (Sec.k+1) → ℝ} {R : Gate α d}
  {J : Fin N → Matrix ι ι ℂ} {X : Matrix ι ι ℂ} {c : ℝ}

variable [Nonempty α] [NeZero d] {B : Rep S.𝔤 (Fin N)}

variable {s : ℝ} {x : Fin N → ℝ} {H : Matrix α α ℂ} {p : One N}

variable {I : Type} [Fintype I] {Q : PairSpectrum A B I} {D : ℝ} {g : I → ℤ}

def overlapCost (S : Setting N d) (J K D G : ℝ) :=
  16*J*N*S.𝔤.Cadj*G + 4*J*D*N + K

lemma test_degree {J K : ℝ} (hj : 0 ≤ J)
    (ht : ∀ U : Matrix α α ℂ, hn (degree A s x * U)^2 ≤
      J * ip U (slice A B p s * U) + K*s*hn U^2)
    (hh : pᴴ=p) (hi : p*p=p)
    (h₀ : ∀ i, -1 ≤ g i ∧ g i ≤ 1) (h₂ : ∀ j, |Q.x j - (g j:ℝ)*s| ≤ D)
    (hd : 0 ≤ D) (hs : 4*D ≤ s) (U : Matrix α α ℂ) :
    hn (degree A s x * U)^2 ≤
      2*J*s^2 * hn (band Q g 1 * (U ⊗ₖ p))^2 +
      (4*J*D*N+K)*s * hn U^2 := by
  have hs' : 0 ≤ s := by linarith
  have he := mul_le_mul_of_nonneg_left (slice_upper hh hi h₀ h₂ hd hs U) hj
  have hn := mul_le_mul_of_nonneg_left (grade_norm hh hi)
    (show 0 ≤ 4*J*D*s*hn U^2 by positivity)
  linarith only [ht U,he,hn]

theorem opposite_bound {J K G : ℝ} (hj : 0 ≤ J)
    (ht : ∀ U : Matrix α α ℂ, hn (degree A s x * U)^2 ≤
      J * ip U (slice A B p s * U) + K*s*hn U^2)
    (h : WeightLine A s x H) (hb : IsAdjoint B)
    (hp : B.act x * p = -p) (hh : pᴴ=p) (hi : p*p=p)
    (h₀ : ∀ i, -1 ≤ g i ∧ g i ≤ 1) (h₂ : ∀ j, |Q.x j - (g j:ℝ)*s| ≤ D)
    (hd : 0 ≤ D) (hs : 4*D ≤ s) (ha : 0 < N*A.cT)
    (hG : N*A.cT-s^2*(x ⬝ᵥ x) ≤ G*s)
    (he : ∀ i X, A.cas (Sec.P i X) = (e i:ℂ) • Sec.P i X)
    (i : Fin (Sec.k+1)) :
    dim (A:=A) Sec i * (meanDegree A s x (e i)^2 - s*overlapCost S J K D G) ≤
      4*J*s^2 * overlapMass Q g Sec i := by
  have hm := (degree_jensen he ha i h).trans (sum_le_sum fun t _ =>
    test_degree hj ht hh hi h₀ h₂ hd hs (Sec.P i (unit t)*H))
  rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,mass_line Sec i h] at hm
  have h₁ := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) (Fintype.card α))
  have h₂' := mul_le_mul_of_nonneg_left (column_mass h hb hp hh hi h₀ h₂ hd hs Sec i)
    (show 0 ≤ 2*J by positivity)
  have hg := S.𝔤.Cadj_pos
  have hdim := dim_pos (A:=A) Sec i
  have h₃ := mul_le_mul_of_nonneg_left hG
    (show 0 ≤ 16 * J * dim (A:=A) Sec i * N * S.𝔤.Cadj by positivity)
  unfold overlapCost
  rw [dimension_eq] at h₂' h₃ ⊢
  linarith only [h₁,h₂',h₃]

end Casimir

end Kpz.ThermalRegister
