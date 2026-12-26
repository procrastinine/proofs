import Kpz.Fluctuation.JointTest
import Kpz.Profile.ScatterMomentSelect

/-!
# Non-Gaussianity at two distinct times

Symmetry of all Gaussian phase pairings would make evolution over
twice the elapsed time the identity. Every finite tapered block
would then have zero change. Its limit is an integrated transfer
whose variance is strictly positive at every nonzero time.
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

open Kpz.Transport Kpz.Fibre Kpz.Profile.Cut Kpz.ZeroMomentum

variable {q : Mat (Fin d)} {b : ℕ → ℤ} {t : ℝ} {X Y : ℕ → Hs d}

open UniformSpace

open Kpz.ModeExclusion.Quantum

variable {Z : ℕ → Hs d} {F : Window d L}

variable {A B : Operator d}

open MeasureTheory WeakDual
open scoped IsMulCommutative ENNReal CompactlySupported

variable {V : Space d ≃ₗᵢ[ℂ] Space d}

variable {M : ℕ → ℕ} (hb : Located b) (hL : Sized L)

open ProbabilityTheory
open scoped NNReal
variable {v w : Space d}

theorem flux_variance {G : ℝ → ℝ} (h : StrongLimit q G) (hd : 2 ≤ d)
    (hh : qᴴ = q) (hq : q ≠ 0) (ht : trace q = 0) (t : ℝ) :
    ‖flux hd hh ht t‖^2 = chi q * momentCoefficient G 1 * |t|^(2/3:ℝ) :=
  tendsto_nhds_unique ((strong_transfer hd hh ht t).vec_norm.pow 2)
    (transfer_variance h hd hh hq ht t)

theorem flux_nonzero (hd : 2 ≤ d) (hh : qᴴ = q) (hq : q ≠ 0) (ht : trace q = 0)
    (hu : t ≠ 0) : flux hd hh ht t ≠ 0 := by
  obtain ⟨G,_,h,_⟩ := exchange_frequency hd hh hq ht
  have h₁ := h.momentCoefficient_pos hd hh hq ht (show (0:ℝ) < 1 by norm_num)
    (by norm_num)
  have hc := chi_pos hh hq
  have hp : 0 < ‖flux hd hh ht t‖^2 := by
    rw [flux_variance h hd hh hq ht]
    have := abs_pos.mpr hu
    positivity
  intro he
  simp [he] at hp

theorem evolution_nontrivial (hd : 2 ≤ d) (ht : t ≠ 0) :
    ¬ ∀ x, evolution hd t x = x := by
  obtain ⟨S,_,_⟩ := permLaxFamilyExists d hd
  let i : Fin (d^2-1) := ⟨0,by have := Nat.pow_le_pow_left hd 2;omega⟩
  have h₁ := S.V.herm i
  have h₂ := (Optical.basis_charge S i).2
  have h₃ := S.V.trace_T i
  intro h
  have hl := flux_ramp hd h₁ h₂ h₃ t
  apply flux_nonzero hd h₁ h₂ h₃ ht
  exact tendsto_nhds_unique hl (tendsto_const_nhds.congr fun R => by rw [h,sub_self])

/-- The linear colour fields at zero and any nonzero time fail
a necessary condition for joint Gaussianity. -/
theorem not_jointly_gaussian (hd : 2 ≤ d) (ht : t ≠ 0) :
    ¬ GaussianPair (flow hd t) := by
  intro h
  exact evolution_nontrivial hd (show t+t ≠ 0 by intro he;apply ht;linarith) (h.double hd)

theorem non_gaussian_difference (hd : 2 ≤ d) (ht : t ≠ 0) :
    ∃ v w : Space d, LinearProbe v ∧ LinearProbe w ∧
      ¬ HasGaussianLaw (reading (flow hd t w - v)) (fieldLaw d) := by
  have h := not_jointly_gaussian hd ht
  unfold GaussianPair at h
  push Not at h
  exact h

end Kpz.Fluctuation
