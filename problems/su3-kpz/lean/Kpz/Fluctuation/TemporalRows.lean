import Kpz.Fluctuation.Products
import Kpz.Fluctuation.Exponential
import Kpz.Fluctuation.SpectralIntegral
import Kpz.Profile.ScatterGaugeTimeLimit

/-!
# Rows at the labels used for time evolution

The width of a row is rounded to a positive integer. For every
fixed positive rescaled width this rounding has no effect on its
limit. We can therefore average either orientation with the same
integrable weight as in the time approximation.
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

open MeasureTheory ProbabilityTheory Kpz.Transport Kpz.Fibre Kpz.Profile.Cut
open scoped ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}
  {q Q : Mat (Fin d)} {D : ChargeSpectrum Q κ} {f g : ℕ → ℝ × Ω → ℂ}
  {X Y Z : ℕ → Hs d}

open Kpz.Profile.Gauge Kpz.Profile.Gauge.Shear Contact Contact.Scales Optical Scatter.Cell
open Kpz.ZeroMomentum

variable [IsMarkovKernel κ] {m : ℕ} {S : Kpz.LaxFamily.Setting m d}
  {hS : IsDefiningSU S} {J : JointRows hS q Q κ}
  {C : Cutoff} {ε t : ℝ} {B : ℝ}

lemma temporal_scale {p : Place} (he : 0 < ε) (hp : p ∈ Shear.upper) :
    Scaling (fun N : ℕ => ⌊N*ε*p.1⌋₊-1+1) (fun N => N*ε*p.2)
      (ε*p.1) (ε*p.2) := by
  have h₁ : 0 < p.1 := hp
  have h := (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const (mul_pos he h₁)
  refine ⟨?_,?_,by positivity⟩
  · have hu := (tendsto_nat_floor_div_atTop.comp h).mul_const (ε*p.1)
    rw [one_mul] at hu
    refine hu.congr' ?_
    filter_upwards [h.eventually (eventually_ge_atTop 1)] with N hN
    have hw : 1 ≤ ⌊(N:ℝ)*(ε*p.1)⌋₊ := Nat.le_floor (by simpa using hN)
    simp only [Function.comp_apply,mul_assoc,Nat.sub_add_cancel hw]
    rw [div_mul_eq_div_div,div_mul_cancel₀ _ (mul_pos he h₁).ne']
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hn
    rw [mul_assoc,mul_div_cancel_left₀ _ (by positivity)]

def label (i : Fin (d-1)) (b : Bool) (M : ℝ) (p : Place) :=
  (((timeMark i M p).1,b),(timeMark i M p).2)

lemma measurable_label (i : Fin (d-1)) (b : Bool) (M : ℝ) :
    Measurable (label i b M) :=
  ((measurable_timeMark i M).fst.prodMk measurable_const).prodMk (measurable_timeMark i M).snd

def averagedRow (J : JointRows hS q Q κ) (C : Cutoff) (ε : ℝ) (i : Fin (d-1))
    (b : Bool) (N : ℕ) (w : ℝ × Ω) :=
  ∫ p in Shear.upper, (unitWeight C d p:ℂ) * J.signed w (label i b (N*ε) p).1 (label i b (N*ε) p).2

def weightedSample (hS : IsDefiningSU S) (C : Cutoff) (ε : ℝ) (i : Fin (d-1))
    (b : Bool) (X : ℕ → Hs d) (N : ℕ) (p : Place) :=
  (unitWeight C d p:ℂ) • orientedRow (rectangularRows S hS)
    (label i b (N*ε) p).1 (label i b (N*ε) p).2 (X N)

theorem average_image (hJ : J.Physical) (C : Cutoff) (he : 0 < ε)
    (i : Fin (d-1)) (b : Bool) (hx : Inside J.spectrum X) (hX : Strong X) :
    let G := weightedSample hS C ε i b X
    let μ := volume.restrict Shear.upper
    (∃ M, Dominated μ G (fun p => |unitWeight C d p| * M)) ∧
      Inside J.spectrum (average μ G) ∧
      Multiplies J.spectrum (averagedRow J C ε i b) X (average μ G) := by
  let T := fun (N : ℕ) (p : Place) =>
    orientedRow (rectangularRows S hS) (label i b (N*ε) p).1 (label i b (N*ε) p).2
  let P := fun (N : ℕ) (p : Place) (w : ℝ × Ω) =>
    J.signed w (label i b (N*ε) p).1 (label i b (N*ε) p).2
  have hr := rectangularRows_real S hS
  refine multiplier_integral hJ.surjective (unit_integrable C d) T P
    (fun N x => (hr.measurable x).comp_measurable (measurable_label i b _))
    (fun N => J.signed_measurable.comp (measurable_snd.prodMk
      ((measurable_label i b _).comp measurable_fst)))
    (fun N p => (hr.decay _ _).contraction)
    (fun _ _ _ => J.signed_unit _ _ _) ?_
    (fun _ _ => J.signed_diagonal _ _) (shape_measurable C d) hx hX
  filter_upwards [ae_restrict_mem measurable_upper] with p hp
  intro X hX
  exact oriented_strong hS (s := fun N => ⌊(N:ℝ)*ε*p.1⌋₊-1) i b
    (temporal_scale he hp) hX

theorem average_preserves (hJ : J.Physical) (C : Cutoff) (he : 0 < ε)
    (i : Fin (d-1)) (b : Bool) :
    Preserves J.spectrum (averagedRow J C ε i b) := by
  intro X hx hX
  obtain ⟨⟨_,hg⟩,hy,hw⟩ := average_image hJ C he i b hx hX
  exact ⟨_,hy,hg.strong,hw⟩

end Kpz.Fluctuation
