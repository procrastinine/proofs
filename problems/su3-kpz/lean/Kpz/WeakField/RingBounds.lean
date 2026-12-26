import Kpz.WeakField.TestNorm
import Kpz.WeakField.LowerSlope

/-!
# Uniform bounds for the norms of the two conserved tests

After the spin tilt the Gibbs exponent is still a sum of bounded
nearest-neighbour terms. The periodic variance bound applies to
another tilt by either the spin or its companion conserved charge.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows
open Kpz.ThermalState Kpz.ThermalHierarchy Kpz.Yangian.Periodic Kpz.Setting
open Kpz.Yangian hiding centered
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.WeakField

variable {d m n : ℕ} [NeZero d] [NeZero m] [NeZero n] {K : ℝ}

namespace Experiment

variable (E : Experiment d) {s t : ℝ}

def Variances (m : ℕ) (hn : 4 ≤ n) (s B : ℝ) :=
  let T := tilt (hamiltonian hn E.h) E.β (hamiltonian hn E.q) s
  Controlled T (hamiltonian hn E.q) B (m*n:ℕ) ∧
    Controlled T (hamiltonian hn E.x) B (m*n:ℕ)

theorem uniform_variance (d m : ℕ) [NeZero d] [NeZero m] (hK : 1 ≤ K) :
    ∃ B : ℝ, 0 < B ∧ ∀ E : Experiment d, E.Bounded K → ∀ {n : ℕ} [NeZero n]
      (hn : 4 ≤ n) (s : ℝ), |s| ≤ 1 → E.Variances m hn s B := by
  have hk := zero_lt_one.trans_le hK
  obtain ⟨C,hC,h⟩ := uniform_tilt d (by positivity : 0 ≤ K*K+K)
  refine ⟨C+1,by positivity,?_⟩
  intro E he n _ hn s hs
  have h₁ : ‖tilt E.h E.β E.q s‖ ≤ K*K+K := by
    refine (tilt_norm _ _ he.temp hs).trans ?_
    rw [abs_of_nonneg hk.le]
    exact add_le_add (mul_le_mul_of_nonneg_left he.energy hk.le) he.spin
  have h₂ : K ≤ K*K+K := le_add_of_nonneg_left (by positivity)
  have h₃ : C*n ≤ (C+1)*((m*n:ℕ):ℝ) := by
    exact mul_le_mul (le_add_of_nonneg_right zero_le_one)
      (by exact_mod_cast Nat.le_mul_of_pos_left n (NeZero.pos m)) (by positivity) (by positivity)
  have hb (W : Two d) (hw : Wᴴ = W) (hw' : ‖W‖ ≤ K) :
      Controlled (tilt (hamiltonian hn E.h) E.β (hamiltonian hn E.q) s)
        (hamiltonian hn W) (C+1) (m*n:ℕ) := by
    intro t ht
    rw [tilt_hamiltonian hn E.h]
    refine le_trans ?_ h₃
    exact h hn (tilt_herm E.energy E.spin E.β s) hw h₁ (hw'.trans h₂) (Equiv.refl _)
      rfl rfl (by rw [abs_one]; exact hK.trans h₂) ht
  exact ⟨hb E.q E.spin he.spin,hb E.x E.test he.test⟩

open Kpz.Singlet

/-- The current autocorrelation per microscopic site on the ring. -/
def current (m : ℕ) (hn : 4 ≤ n) (s t : ℝ) :=
  let H := hamiltonian hn E.h
  let J := hamiltonian hn E.j
  (connected (tilt H E.β (hamiltonian hn E.q) s) 1 J (evo H t J)).re / (m*n:ℕ)

end Experiment

end Kpz.WeakField
