import Kpz.ModeExclusion.PulseChannel
import Kpz.Profile.WaveExchange
import Kpz.Profile.ScatterOrbitChannels
import Kpz.Rows.Stack

/-!
# A product of physical gates and the scalar transfer estimate

The order on registers here is the order used for the exchange E. Thus
the two ordered factors of the product are the larger gate followed by
the smaller gate in matrix multiplication, with the smaller gate acting
first on vectors. The same convention applies along an entire interval.
-/
noncomputable section

open Matrix Finset Kpz.CurrentBound Kpz.Rows Kpz.Rows.Gate
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.Braid
open Kpz.LaxFamily Kpz.Lax Kpz.Profile.Cut.Contact
open scoped Kronecker

namespace Kpz.ModeExclusion.Quantum

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] {n d a b s t : ℕ} [NeZero d]
  {S : Kpz.LaxFamily.Setting n d} {R : RectangleModule ι d a s}
  {W : RectangleModule κ d b t} {D : Mat (ι × κ)} {v : ℝ}

open RectangleModule Kpz.Setting Kpz.Fibre Kpz.Profile.Cut
open scoped InnerProductSpace

/-- Order the two factors without changing the register indices. -/
def directed (G : Gate ι d) (H : Gate κ d) := (G.dagger.stack H.dagger).dagger

omit [Nonempty ι] [Nonempty κ] [NeZero d] in
lemma directed_gate (G : Gate ι d) (H : Gate κ d) :
    (directed G H).R = eA1 κ d G.R * eB1 ι d H.R := by
  rw [directed, dagger_R, stack_R, dagger_R, dagger_R,
    conjTranspose_mul, gA_conjTranspose, gB_conjTranspose,
    conjTranspose_conjTranspose, conjTranspose_conjTranspose]
  rfl

lemma directed_interval (G : Gate ι d) (H : Gate κ d) (m : ℕ) :
    (directed G H).Ug (r := m) = eA2 κ G.Ug * eB2 ι H.Ug := by
  rw [composite_site]
  change UgOf (directed G H).R = _
  rw [directed_gate]

lemma directed_site (G : Gate ι d) (H : Gate κ d) {m : ℕ} (A : Mat (Cfg d m)) :
    (directed G H).TcU A = H.TcU (G.TcU A) := by
  rw [composite_channel]
  change TcOf (directed G H).R A = _
  rw [directed_gate]

omit [Nonempty ι] [NeZero d] in
lemma spectral_phase (A : Matrix (Fin d) (Fin d) (Mat ι)) (v : ℝ) :
    flatten (spectralFactor A v 0) = Complex.I • phase (flatten A) v := by
  rw [spectralFactor, zero_add, map_add, map_smul, map_smul, map_one, phase,
    smul_sub, smul_smul, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_smul,
    sub_neg_eq_add, add_comm]

def pairedRow (hS : IsDefiningSU S) (R : RectangleModule ι d a s)
    (W : RectangleModule κ d b t) (ha : a ≤ d) (ha₁ : 1 ≤ a)
    (hb : b ≤ d) (hb₁ : 1 ≤ b) (v : ℝ) :=
  directed (R.realGate S hS ha ha₁ 0) (W.realGate S hS hb hb₁ v)

theorem paired_product (hS : IsDefiningSU S) (R : RectangleModule ι d a s)
    (W : RectangleModule κ d b t) (ha : a ≤ d) (ha₁ : 1 ≤ a)
    (hb : b ≤ d) (hb₁ : 1 ≤ b) (v : ℝ) :
    Product (pairedRow hS R W ha ha₁ hb hb₁ v) R W v := by
  let r := halfWidth a s
  let w := Real.sqrt (halfWidth b t ^ 2 + v^2)
  have hr : 0 < r := (front_radius (κ := κ) R ha ha₁).pos
  have hw : 0 < w := by
    have := (back_radius (ι := ι) W hb hb₁).pos
    unfold w
    positivity
  refine ⟨-((r:ℂ)⁻¹ * (w:ℂ)⁻¹), ?_, ?_⟩
  · rw [norm_neg,norm_mul,norm_inv,norm_inv,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg hr.le,Real.norm_of_nonneg hw.le]
    change r⁻¹ * w⁻¹ * r * w = 1
    field_simp
  · rw [pairedRow, directed_gate, realGate_R, realGate_R, R.rof, W.rof,
      zero_pow (by decide),zero_add,Real.sqrt_sq hr.le,
      add_comm (v^2),map_smul,map_smul,Cut.first_factor,Cut.last_factor,
      spectral_phase,spectral_phase,smul_mul_smul_comm,smul_mul_smul_comm,
      Complex.I_mul_I,smul_smul,mul_neg_one]
    simp [phase,frontAxis,backAxis,r,w]

end Kpz.ModeExclusion.Quantum
