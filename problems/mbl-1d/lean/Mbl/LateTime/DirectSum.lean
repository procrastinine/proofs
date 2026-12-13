module

public import Mbl.LateTime.FrontTime
public import Mbl.Localization.Blocks

/-!
# One dephasing estimate for arbitrarily many exterior states

Each block may have its own dynamics, observables and energy
eigenbasis. The separation of pair sums is only tested within
blocks. Exact degeneracy between blocks is unrestricted.
-/

@[expose] public section
noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Mbl.LateTime

open Memory Mbl.Localization

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω] [DecidableEq Ω]

lemma propagator_direct_sum (H : Ω → Matrix ι ι ℂ) (t : ℝ) :
    propagator (blockDiagonal H) t = blockDiagonal (fun a => propagator (H a) t) := by
  let : NormedAlgebra ℚ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  rw [propagator, ← blockDiagonal_smul, ← blockDiagonal_smul, exp_blockDiagonal]
  congr 1
  funext a
  rw [Pi.coe_exp]
  rfl

lemma orbit_direct_sum (H A : Ω → Matrix ι ι ℂ) (t : ℝ) :
    orbit (blockDiagonal H) (blockDiagonal A) t =
      blockDiagonal (fun a => orbit (H a) (A a) t) := by
  simp only [orbit, mixedOrbit, propagator_direct_sum, star_eq_conjTranspose,
    blockDiagonal_conjTranspose, ← blockDiagonal_mul]

lemma commutator_direct_sum (H A B : Ω → Matrix ι ι ℂ) (t : ℝ) :
    commutatorSquare (blockDiagonal H) (blockDiagonal A) (blockDiagonal B) t =
      blockDiagonal (fun a => commutatorSquare (H a) (A a) (B a) t) := by
  simp only [commutatorSquare, orbit_direct_sum, ← blockDiagonal_mul,
    ← blockDiagonal_sub, star_eq_conjTranspose, blockDiagonal_conjTranspose]
  rfl

lemma mean_direct_sum {F : Ω → ℝ → Matrix ι ι ℂ} (hf : ∀ a, Continuous (F a)) (T : ℝ) :
    mean (fun t => blockDiagonal (fun a => F a t)) T = blockDiagonal (fun a => mean (F a) T) := by
  have hc : Continuous (fun t => blockDiagonal (fun a => F a t)) := by
    refine continuous_matrix fun ⟨i,a⟩ ⟨j,b⟩ => ?_
    by_cases hab : a = b
    · subst b
      simp only [blockDiagonal_apply_eq]
      exact (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.continuous.comp (hf a)
    simp only [blockDiagonal_apply_ne _ _ _ hab]
    exact continuous_const
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [← mean_entry hc]
  by_cases hab : a = b
  · subst b
    simp only [blockDiagonal_apply_eq, mean_entry (hf a)]
  simp only [blockDiagonal_apply_ne _ _ _ hab]
  simp [mean]

variable {H A B U : Ω → Matrix ι ι ℂ} {E : Ω → ι → ℝ} {δ T : ℝ}

theorem direct_sum_fronttime
    (hU : ∀ a, U a ∈ unitary (Matrix ι ι ℂ))
    (hE : ∀ a, coords (U a) (H a) = realDiag (E a))
    (hδ : 0 < δ) (hT : 0 < T) (hpair : ∀ a, PairGap (E a) δ)
    (hA : ∀ a, (A a).IsHermitian) (ha : ∀ a, A a * A a = 1)
    (hB : ∀ a, (B a).IsHermitian) (hb : ∀ a, B a * B a = 1)
    (hx : ∀ a i, coords (U a) (A a) i i = 0) (hy : ∀ a i, coords (U a) (B a) i i = 0) :
    ‖mean (commutatorSquare (blockDiagonal H) (blockDiagonal A) (blockDiagonal B)) T -
      (1 + 1)‖ ≤ 36 / (T*δ) := by
  let F := fun a => commutatorSquare (H a) (A a) (B a)
  have hc (a) : Continuous (F a) :=
    commutatorSquare_continuous (hermitian_of_levels (hU a) (hE a)) _ _
  rw [show commutatorSquare (blockDiagonal H) (blockDiagonal A) (blockDiagonal B) =
      (fun t => blockDiagonal fun a => F a t) from funext (commutator_direct_sum H A B),
    mean_direct_sum hc]
  have hh := Blocks.norm_le (H := fun a => mean (F a) T - (1 + 1))
    (by positivity : 0 ≤ 36 / (T*δ))
    (fun a => fronttime (hU a) (hE a) hδ hT (hpair a) (hA a) (ha a) (hB a) (hb a)
      (hx a) (hy a))
  rw [← blockDiagonal_one, ← blockDiagonal_add, ← blockDiagonal_sub]
  exact hh

end Mbl.LateTime
