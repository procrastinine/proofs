import Kpz.ThermalCurrent.VertexPowerScalar
import Kpz.ThermalRegister.SpinEnergy

/-!
# Dual root data for powers of a cominuscule weight

In the dual product the trivial sector fixes the additive
Casimir constant. Orthogonality of the lowering coordinates then
gives a uniform lower bound on every nonscalar sector as well as
the coordinate chart for both orientations of a thermal buffer.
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

variable [Nonempty α] {Sec : LaxData.Sectors A.T} {Γ : LongRoots I L}

structure PowerDual (Sec : LaxData.Sectors A.T) (s : ℕ)
    (Γ : LongRoots I L) (ρ : L → ℝ) where
  e : Fin (Sec.k+1) → ℝ
  casimir : ∀ i X, A.cas (Sec.P i X) = (e i:ℂ) • Sec.P i X
  roots : DualRoots (endSpectrum Sec e casimir) s 1 Γ ρ
  origin : roots.highest 0 = 0

namespace PowerDual

variable (D : PowerDual (A:=A) Sec s Γ ρ)
include D

theorem chart : DualChart A s 1 (DualRoots.origin Γ ρ) :=
  ⟨Sec,D.e,D.casimir,⟨D.roots.steps⟩⟩

theorem eigen (j : Fin (Sec.k+1)) :
    D.e j = rootCasimir ρ (D.roots.highest j) := by
  have h := D.roots.casimir j
  have hz := D.roots.casimir 0
  rw [D.origin,zero_dotProduct,dotProduct_zero] at hz
  change D.e 0 / 2 - N * A.cT = _ at hz
  have h₀ : D.e 0 = 0 := by
    have he := D.casimir 0 1
    rw [Sec.P_zero_apply,← ntr,ntr_one,one_smul] at he
    rw [show A.cas 1 = 0 by simp [Rep.cas]] at he
    exact Complex.ofReal_eq_zero.mp ((smul_eq_zero.mp he.symm).resolve_right one_ne_zero)
  rw [h₀] at hz
  change D.e j / 2 - N * A.cT = _ at h
  unfold rootCasimir
  linarith only [h,hz]

theorem lower (hρ : ∀ i, 0 ≤ ρ ⬝ᵥ Γ.γ i) (j : Fin (Sec.k+1)) (hj : j ≠ 0) :
    2 ≤ D.e j := by
  have hn : ∃ i, D.roots.m j i ≠ 0 := by
    by_contra! hz
    apply D.roots.distinct.ne hj
    rw [D.origin,D.roots.coordinates]
    simp [LongRoots.lower,hz]
  obtain ⟨i,hi⟩ := hn
  have ht : 1 ≤ ((D.roots.m j i):ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi
  have hh : 1 ≤ ∑ k, ((D.roots.m j k):ℝ)^2 :=
    (one_le_pow₀ ht).trans (single_le_sum (f:=fun k => ((D.roots.m j k):ℝ)^2)
      (fun _ _ => sq_nonneg _) (mem_univ i))
  have hp : 0 ≤ ρ ⬝ᵥ Γ.lower (fun i => D.roots.m j i) := by
    simp only [LongRoots.lower,dotProduct_sum,dotProduct_smul,smul_eq_mul]
    exact sum_nonneg (fun k _ => mul_nonneg (Nat.cast_nonneg _) (hρ k))
  rw [D.eigen,rootCasimir,D.roots.coordinates,Γ.lower_norm]
  exact le_add_of_le_of_nonneg (by linarith only [hh]) (by positivity)

end PowerDual
end Kpz.ThermalCurrent
