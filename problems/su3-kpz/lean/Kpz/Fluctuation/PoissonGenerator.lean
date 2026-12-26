import Kpz.Fluctuation.RandomCurrent
import Kpz.Fluctuation.SpatialAction

/-!
# The Poisson integral for the time generator

Changing both half-plane coordinates by the same positive factor gives
the generator directly in terms of the unscaled continuum rows and
the Poisson density at the chosen cutoff.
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

open MeasureTheory Kpz.Profile.Gauge Kpz.Profile.Gauge.Shear Contact Contact.Scales Optical Scatter.Cell
variable {m : ℕ} {S : Kpz.LaxFamily.Setting m d}
  (hS : IsDefiningSU S) {s k' : ℕ → ℕ} {u z : ℕ → ℝ} {r v ε : ℝ}

open scoped Pointwise

lemma poisson_scale (C : Cutoff) (d : ℕ) [NeZero d] (he : 0 < ε) (p : Place) :
    continuumWeight C d 1 ε (ε*p.1) (ε*p.2) = (ε^5)⁻¹ * unitWeight C d p := by
  have hd : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
  change _ = (ε^5)⁻¹ * continuumWeight C d 1 1 p.1 p.2
  by_cases hp : p.1 ∈ Set.Icc (1:ℝ) (2*1)
  · have hy : p.1 ∈ Set.Icc (1/4:ℝ) 3 :=
      ⟨by linarith [hp.1],by linarith [hp.2]⟩
    have h₁ := continuumWeight_scale C hd (a:=1) le_rfl 1 one_pos hy p.2
    rw [one_mul] at h₁
    have h₂ := direction_scale 1 he p.2
    rw [one_mul] at h₂
    rw [continuumWeight_scale C hd (a:=1) le_rfl 1 he hy, h₁, h₂,
      abs_mul,abs_of_pos he,show ε + ε*|p.2| = ε*(1+|p.2|) by ring,
      show 4+(1:Fin 2).val = 5 from rfl,mul_pow]
    rw [div_eq_mul_inv,mul_inv,div_eq_mul_inv]; ring
  · have hn : ε*p.1 ∉ Set.Icc ε (2*ε) := by
      intro h
      apply hp
      constructor
      · exact (mul_le_mul_iff_right₀ he).mp (by simpa using h.1)
      · exact (mul_le_mul_iff_right₀ he).mp (h.2.trans (by ring_nf; exact le_rfl))
    rw [continuumWeight_zero C d 1 he hn,continuumWeight_zero C d 1 one_pos hp,mul_zero]

lemma scale_halfplane (he : 0 < ε) : ε • Shear.upper = Shear.upper := by
  ext p
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact mul_pos he hq
  · intro hp
    exact ⟨ε⁻¹ • p,mul_pos (inv_pos.mpr he) hp,smul_inv_smul₀ he.ne' p⟩

lemma continuumRow_scale (i : Fin (d-1)) (o : Bool) (he : 0 < ε)
    {p : Place} (hp : p ∈ Shear.upper) :
    continuumRow hS i o one_pos (ε • p) = continuumRow hS i o he p := by
  have hq : ε • p ∈ Shear.upper := mul_pos he hp
  rw [continuumRow_eq hS i o one_pos hq,continuumRow_eq hS i o he hp]
  have h := temporal_scale one_pos hq
  rw [one_mul,one_mul] at h
  exact LinearIsometry.ext (rowLimit_unique hS i o h (temporal_scale he hp))

def imaginaryAction (i : Fin (d-1)) (p : Place) (x : Space d) :=
  (-Complex.I/2) • (continuumRow hS i true one_pos p x -
    continuumRow hS i false one_pos p x)

lemma poisson_change (he : 0 < ε) (f : Place → Space d) :
    (∫ p in Shear.upper, f p) =
      (ε^2:ℝ) • ∫ p in Shear.upper, f (ε • p) := by
  rw [Measure.setIntegral_comp_smul_of_pos volume f Shear.upper he,scale_halfplane he,
    show Module.finrank ℝ Place = 2 by
      change Module.finrank ℝ (ℝ × ℝ) = 2
      rw [Module.finrank_prod,Module.finrank_self],
    smul_inv_smul₀ (by positivity)]

theorem regularized_integral (C : Cutoff) (he : 0 < ε) (x : Space d) :
    regularized hS C ε x = ∑ i, ∫ p in Shear.upper,
      (continuumWeight C d 1 ε p.1 p.2:ℂ) • imaginaryAction hS i p x := by
  rw [regularized,dite_eq_left he,smul_apply,sum_apply,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [poisson_change he,imaginaryRow,smul_apply,
    sub_apply,rowAverage_apply,rowAverage_apply,
    ← integral_sub (row_integrable hS C i true he x) (row_integrable hS C i false he x),
    ← integral_smul,← integral_smul,← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurable_upper] with p hp
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,poisson_scale C d he,imaginaryAction,
    continuumRow_scale hS i _ he hp,← smul_sub,← Complex.coe_smul,Complex.ofReal_mul,
    Complex.ofReal_inv,Complex.ofReal_pow,smul_smul]
  congr 1
  field_simp

end Kpz.Fluctuation
