import Kpz.Fluctuation.ContinuumRow
import Kpz.Fluctuation.VectorIntegral

/-!
# Strong continuity in the two row parameters

On the positive half-plane the lattice approximation may follow any
converging sequence of points. This also gives measurability of each
orbit of the rows, so that it can be integrated against a cutoff.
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

lemma scaling_varying (he : 0 < ε) {p : Place} (hp : p ∈ Shear.upper)
    {a : ℕ → Place} (ha : Tendsto a atTop (𝓝 p)) :
    Scaling (fun N => ⌊(N:ℝ)*ε*(a N).1⌋₊-1+1) (fun N => N*ε*(a N).2)
      (ε*p.1) (ε*p.2) := by
  have hw : 0 < ε*p.1 := mul_pos he hp
  have h := (continuous_fst.continuousAt.tendsto.comp ha).const_mul ε
  refine ⟨?_,?_,hw⟩
  · have hu := floor_scaled h tendsto_natCast_atTop_atTop
      (h.eventually (le_mem_nhds hw))
    refine hu.congr' ?_
    filter_upwards [hu.eventually (lt_mem_nhds hw)] with N hn
    have hm : 1 ≤ ⌊(N:ℝ)*(ε*(a N).1)⌋₊ := by
      apply Nat.one_le_iff_ne_zero.2
      intro he
      simp [he] at hn
    rw [Function.comp_apply,mul_assoc,Nat.sub_add_cancel hm]
  · refine ((continuous_snd.continuousAt.tendsto.comp ha).const_mul ε).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hn
    rw [Function.comp_apply,mul_assoc, mul_div_cancel_left₀ _ (by positivity)]

def atPoint (i : Fin (d-1)) (o : Bool) (ε : ℝ) (N : ℕ) (p : Place) :=
  microRow hS i o ⌊(N:ℝ)*ε*p.1⌋₊.pred (N*ε*p.2)

theorem row_varying (i : Fin (d-1)) (o : Bool) (he : 0 < ε)
    {p : Place} (hp : p ∈ Shear.upper) {a : ℕ → Place} (ha : Tendsto a atTop (𝓝 p))
    (hx : Strong X) :
    ∃ hy : Strong (fun N => atPoint hS i o ε N (a N) (X N)),
      hy.vec = continuumRow hS i o he p hx.vec := by
  have hs := scaling_varying he hp ha
  refine ⟨oriented_strong hS (s:=fun N => ⌊(N:ℝ)*ε*(a N).1⌋₊-1) i o hs hx,?_⟩
  rw [continuumRow_eq hS i o he hp]
  exact (rowLimit_vec hS i o hs hx).symm.trans (rowLimit_unique hS i o hs _ _)

theorem row_continuous (i : Fin (d-1)) (o : Bool) (he : 0 < ε) (x : Space d) :
    ContinuousOn (fun p => continuumRow hS i o he p x) Shear.upper := by
  obtain ⟨X,hx,rfl⟩ := representative x
  rw [continuousOn_iff_continuous_domRestrict]
  refine strong_continuous (fun N p => atPoint hS i o ε N p.val (X N)) ?_
  exact fun p a ha => row_varying hS i o he p.property
    (continuous_subtype_val.continuousAt.tendsto.comp ha) hx

lemma row_integrable (C : Cutoff) (i : Fin (d-1)) (o : Bool) (he : 0 < ε) (x : Space d) :
    IntegrableOn (fun p => (unitWeight C d p:ℂ) • continuumRow hS i o he p x)
      Shear.upper := by
  refine ((unit_integrable C d).abs.mul_const ‖x‖).mono'
    ((Complex.continuous_ofReal.measurable.comp (shape_measurable C d)).aestronglyMeasurable.smul
      ((row_continuous hS i o he x).aestronglyMeasurable measurable_upper))
    (.of_forall fun p => ?_)
  simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, LinearIsometry.norm_map]
  exact le_rfl

end Kpz.Fluctuation
