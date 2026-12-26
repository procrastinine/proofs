import Kpz.ThermalPressure.KernelPaired
import Kpz.ThermalPressure.LazySite
import Kpz.Profile.ScatterMiddleHS

/-!
# Distances between transported spins

The transported spin of a gate is approximated at the cut by its register
charge. Two gates whose registers can be exchanged are placed at a common
cut, and there the difference of their transported spins is approximated by
a register matrix. The norm in the Gibbs state is thus at most a constant
times the normalized Hilbert-Schmidt norm of this matrix, and the constant
depends on the gates only through the size of their end terms.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Filter
open Kpz.ThermalCurrent.Laurent (Swaps)
open Kpz.Profile (normalizedHS normalizedHS_nonneg)
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ThermalPressure.Kernel

variable {d : ℕ} [NeZero d] {α γ : Type} [Fintype α] [DecidableEq α] [Nonempty α]
  [Fintype γ] [DecidableEq γ] [Nonempty γ]
  {η : Bond d} {β B B' : ℝ} {G : GibbsLimit η β} {R : Gate α d} {S : Gate γ d}
  {P : Mat α} {Q : Mat γ} {M : PairM α γ} {x y : G.form.H}

/-- A vector approximated by a register matrix is bounded by its trace norm. -/
lemma register_norm_le {T : Train η R} (h : T.Approximates G (Train.register d P) x 0)
    (hB : T.B ≤ B) : ‖x‖ ≤ splitCost η β B * normalizedHS P := by
  have ht := h.norm (HalfLine.initial_mass T β hB P)
  rwa [add_zero] at ht

/-- The transported spin of one gate. -/
theorem spin_norm (T : Train η R) (hf : Fresh η β R) (hB : T.B ≤ B)
    (hx : Tendsto (fun m => G.form.embed (finiteRegister R P m)) atTop (𝓝 x)) :
    ‖x‖ ≤ splitCost η β B * normalizedHS P :=
  register_norm_le (T.register_approximates (hf.register P) hx) hB

/-- The difference of the transported spins of two gates. -/
theorem spin_distance (T : Train η (joinGate R S)) (hB : T.B ≤ B) (h : Swaps M R.R S.R)
    (hu : Mᴴ * M = 1) (hf : Fresh η β R) (hg : Fresh η β S)
    (hx : Tendsto (fun m => G.form.embed (finiteRegister R P m)) atTop (𝓝 x))
    (hy : Tendsto (fun m => G.form.embed (finiteRegister S Q m)) atTop (𝓝 y)) :
    ‖x - y‖ ≤ splitCost η β B * normalizedHS (Mᴴ * auxHom α γ P * M - siteHom α γ Q) := by
  have h₁ := T.register_left h hu hf hx
  have h₂ := (T.register_right hg hy).smul (-1)
  have h₃ := h₁.add h₂
  have he : Train.register d (turnBy Mᴴ (auxHom α γ P)) + (-1:ℂ) • Train.register d (siteHom α γ Q) =
      Train.register d (Mᴴ * auxHom α γ P * M - siteHom α γ Q) := by
    funext n
    rw [Pi.add_apply,Pi.smul_apply,neg_one_smul,← sub_eq_add_neg]
    simp only [Train.register,turnBy,conjTranspose_conjTranspose,map_sub]
  rw [he,neg_one_smul,← sub_eq_add_neg,mul_zero,add_zero] at h₃
  exact register_norm_le h₃ hB

section
variable {P' : Mat α} {Q' : Mat γ} {z : ℂ}

lemma spin_norm_smul (hP : P' = z • P) (T : Train η R) (hf : Fresh η β R) (hB : T.B ≤ B)
    (hx : Tendsto (fun m => G.form.embed (finiteRegister R P' m)) atTop (𝓝 x)) :
    ‖x‖ ≤ splitCost η β B * ‖z‖ * normalizedHS P := by
  subst hP
  rw [mul_assoc,← Kpz.Profile.Scatter.hs_smul]
  exact spin_norm T hf hB hx

/-- The two charges may carry a common factor. -/
theorem spin_distance_smul (hP : P' = z • P) (hQ : Q' = z • Q)
    (T : Train η (joinGate R S)) (hB : T.B ≤ B) (h : Swaps M R.R S.R)
    (hu : Mᴴ * M = 1) (hf : Fresh η β R) (hg : Fresh η β S)
    (hx : Tendsto (fun m => G.form.embed (finiteRegister R P' m)) atTop (𝓝 x))
    (hy : Tendsto (fun m => G.form.embed (finiteRegister S Q' m)) atTop (𝓝 y)) :
    ‖x - y‖ ≤ splitCost η β B * ‖z‖ *
      normalizedHS (Mᴴ * auxHom α γ P * M - siteHom α γ Q) := by
  subst hP hQ
  refine (spin_distance T hB h hu hf hg hx hy).trans_eq ?_
  rw [map_smul,map_smul,Matrix.mul_smul,Matrix.smul_mul,← smul_sub,
    Kpz.Profile.Scatter.hs_smul]
  ring

end

end Kpz.ThermalPressure.Kernel
