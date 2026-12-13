import Kpz.Headline.TracePositiveWave
import Kpz.Profile.ScatterGaugeSpatial
import Kpz.Profile.WaveUniformOrigin

/-!
# Recovering momentum from the narrow fundamental rows

Choose all rapidities equal to zero in the finite spatial approximation.
The exact allocation of the multiplicities survives the limiting
procedure, as does the upper bound on the full cut error.
-/

noncomputable section

open Real Matrix Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ProbabilityTheory ComplexConjugate

namespace Kpz.Headline.Static

open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell
open Kpz.LaxFamily Kpz.Transport Kpz.Rows.Gate
open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate
open Kpz.Profile.UniformColour.Certificate.Clock Kpz.Profile.UniformColour.Certificate.Clock.Data

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}
  {d n m : ℕ} [NeZero d] {S : Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {J : JointRows hS q Q κ}

open Kpz.Profile.Cut.Contact Kpz.Profile.Cut.Contact.Scales Kpz.Profile.Gauge

variable {t δ N : ℝ}

namespace State

def originSample (P : Gauge.Ruler d m t δ) : P.Sample (Fin 1) where
  label := fun i _ => ⟨0,P.width i,P.pos i⟩
  mult := fun i _ => P.count i
  count := fun _ => by simp
  width := fun _ _ => rfl
  narrow := fun i _ => ⟨P.upper i,P.small,le_rfl,div_nonneg (P.pos i).le (by norm_num)⟩

lemma product_eq (P : Gauge.Ruler d m t δ) (hd : 2 ≤ d) (J : JointRows hS q Q κ)
    (N : ℝ) :
    multiplier J ((originSample P).marks hd N 0) (originSample P).exponent =
      repeated ⟨0,by omega⟩ P.width P.count (rows J N) := by
  funext p
  simp [multiplier,repeated,Gauge.Ruler.Sample.marks,spatialRows,fundamental,
    Gauge.Ruler.Sample.rounded,Gauge.Ruler.Sample.rapidity,Gauge.Ruler.Sample.exponent,
    originSample,Scatter.width,Gauge.moved,Gauge.divisor,rows]

omit [MeasurableSpace Ω] in
private lemma offset_eq (t N : ℝ) (p : ℝ × Ω) :
    Gauge.offset (t*N^2) (liftChart N p) = translation t N p.1 := by
  rw [Gauge.offset,Abel.phase_exp,translation,UniformColour.phase,Complex.ofReal_neg,mul_comm Complex.I]
  rfl

variable [IsMarkovKernel κ]

lemma chart_power (J : JointRows hS q Q κ) {a : Fin (d-1)} {r : Fin m → ℝ}
    {k : Fin m → ℕ} (hn : 0 < N)
    (hi : Integrable (cutDensity (repeated a r k (rows J N)) (Gauge.offset (t*N^2)))
      (brillouin ⊗ₘ κ)) :
    Integrable (fun y => ‖repeated a r k (modes J N) y-translation t N y.1‖^2)
        (momentumMeasure ⊗ₘ chartKernel κ N) ∧
    (∫ y, ‖repeated a r k (modes J N) y-translation t N y.1‖^2
      ∂momentumMeasure ⊗ₘ chartKernel κ N) =
        cutVariance N κ (repeated a r k (rows J N)) (Gauge.offset (t*N^2)) := by
  let f (p : ℝ × Ω) := ‖repeated a r k (rows J N) p-Gauge.offset (t*N^2) p‖^2
  have hm : Measurable f := by
    have hu : Measurable (repeated a r k (rows J N)) := by
      refine repeated_measurable a r k ?_
      exact fun i z => J.measurable.comp
        (show Measurable (fun p : ℝ × Ω => (p,((i,⌊N*z.1⌋₊-1),N*z.2))) from
          measurable_id.prodMk measurable_const)
    exact (hu.sub (offset_unimodular Ω (t*N^2)).1).norm.pow_const _
  have he : (fun y => ‖repeated a r k (modes J N) y-translation t N y.1‖^2) =
      fun y => f (liftChart N y) := by
    funext y
    unfold f
    rw [offset_eq]
    rfl
  rw [he,chart_integrable κ hn hm,chart_integral κ hn hm,cutVariance,← integral_div]
  exact ⟨hi.div_const _,rfl⟩

theorem Based.origin (hd : 2 ≤ d) (j : Fin n)
    {J₀ : JointRows hS (S.V.T j) (normalizedProbe (S.V.T j)) κ}
    {C : State J₀} {D : Cut (RowSpace d)} (h : Based C D) :
    Angular.RankOne.Origin D (fun y => field y ⟨0,by omega⟩) d := by
  intro t ε ht he
  obtain ⟨m,δ,P,hδ,hp⟩ := Gauge.spatial_increment d n hd ht he he
  refine ⟨m,P.width,P.count,fun i => ⟨P.pos i,(P.upper i).trans hδ⟩,?_,?_⟩
  · simp_rw [P.allocation]
    have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by have := P.levels; omega)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ hm]
  · rw [h.measure,h.initial]
    refine C.spatial ⟨0,by omega⟩ P.width P.count (t := t) ?_
    filter_upwards [hp,eventually_gt_atTop (0:ℝ)] with N hN hn
    obtain ⟨hi,ha⟩ := hN (originSample P) 0 (by norm_num) j J₀
    rw [product_eq] at hi ha
    obtain ⟨hi',he'⟩ := chart_power J₀ hn hi
    exact ⟨hi',he'.trans_le ha.le⟩

end State

end Kpz.Headline.Static

