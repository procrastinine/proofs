import Kpz.Headline.TraceDilation
import Kpz.Headline.TraceProfileOrigin

/-!
# Positive reconstruction at two simultaneous scales

The same multiplicities can approximate a translation of length t and
one of length c²t. Multiplying all the widths by c leaves the separation
condition unchanged. Choosing sufficiently many levels controls both
errors, even when c is large.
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
open Angular.RankOne

namespace State

variable {t δ c ε : ℝ}

private def scaled (P : Gauge.Ruler d m t δ) (hc : 0 < c) (hs : c*δ ≤ 1/8) :
    Gauge.Ruler d m (c^2*t) (c*δ) where
  width := fun i => c*P.width i
  count := P.count
  levels := P.levels
  length := mul_pos (sq_pos_of_pos hc) P.length
  positive := mul_pos hc P.positive
  small := hs
  pos := fun i => mul_pos hc (P.pos i)
  upper := fun i => mul_le_mul_of_nonneg_left (P.upper i) hc.le
  spacing := by
    intro i k hik
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (P.spacing i k hik) hc.le
  allocation := by
    intro i
    calc
      _ = c^2*((P.count i : ℝ)*P.width i^2) := by ring
      _ = _ := by rw [P.allocation]; ring

private def small (d n m : ℕ) (t δ ε : ℝ) :=
  δ ≤ 1/8 ∧ ∃ T : ℝ, 0 < T ∧ ∀ᶠ N : ℝ in atTop,
    T ≤ N^2 ∧ spatialError d n t T δ (1/m) (1/N^2) ≤ ε

private lemma many (d n : ℕ) (t c : ℝ) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, small d n m t (c*(1/m)) ε := by
  let T := 32/ε
  have hT : 0 < T := by unfold T; positivity
  have hE : spatialError d n t T (c*0) 0 0 < ε := by
    simp only [spatialError,macroError,T,mul_zero,zero_mul,zero_pow (by decide : (2:ℕ) ≠ 0),
      zero_add,add_zero]
    field_simp
    linarith
  have h₀ : Tendsto (fun m : ℕ => 1/(m:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun m : ℕ => c*(1/(m:ℝ))) atTop (𝓝 0) := by
    simpa using h₀.const_mul c
  have h₁ : Continuous (fun x => spatialError d n t T (c*x) x 0) := by
    unfold spatialError macroError
    fun_prop
  filter_upwards [hs.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/8)),
    ((h₁.tendsto 0).comp h₀).eventually (gt_mem_nhds hE)] with m hm he'
  refine ⟨hm,T,hT,?_⟩
  have hp : Tendsto (fun N : ℝ => N^2) atTop atTop := tendsto_pow_atTop (by decide)
  have hv : Tendsto (fun N : ℝ => 1/N^2) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hp
  have hu : Continuous (spatialError d n t T (c*(1/m)) (1/m)) := by
    unfold spatialError macroError
    fun_prop
  exact (hp.eventually (eventually_ge_atTop T)).and
    (((hu.tendsto 0).comp hv).eventually (ge_mem_nhds he'))

private lemma both (d n : ℕ) (_hc : 0 < c) (ht : 0 < t) (he : 0 < ε) :
    ∃ (m : ℕ) (_P : Gauge.Ruler d m t (1/m)),
      small d n m t (1/m) ε ∧ small d n m (c^2*t) (c*(1/m)) ε := by
  obtain ⟨m,hm,h₀,h₁⟩ := ((eventually_ge_atTop (1:ℕ)).and
    ((many d n t 1 he).and (many d n (c^2*t) c he))).exists
  simp only [one_mul] at h₀
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m from hm)
  obtain ⟨P⟩ := Ruler.exists_ruler d hm ht (show 0 < 1/(m:ℝ) by positivity) h₀.1
  exact ⟨m,P,h₀,h₁⟩

variable [IsMarkovKernel κ] {j : Fin n}
  {J₀ : JointRows hS (S.V.T j) (normalizedProbe (S.V.T j)) κ} {C : State J₀}
  {D : Cut (RowSpace d)}

private lemma Based.sample (h : Based C D) (hd : 2 ≤ d) (P : Gauge.Ruler d m t δ)
    (ha : small d n m t δ ε) :
    let e := fun y => ‖repeated ⟨0,by omega⟩ P.width P.count (field (d := d)) y -
      UniformColour.phase (t*D.p 0 y)‖^2
    Integrable e D.ν ∧ (∫ y, e y ∂D.ν) ≤ ε := by
  obtain ⟨_,T,hT,he⟩ := ha
  dsimp only
  rw [h.measure,h.initial]
  refine C.spatial ⟨0,by omega⟩ P.width P.count (t := t) ?_
  filter_upwards [he,P.eventually,eventually_gt_atTop (0:ℝ)] with N hN hw hn
  obtain ⟨hi,hv⟩ := (originSample P).approximation (show (0:ℝ) ∈ Icc (0:ℝ) 1 by norm_num)
    hn hw hd hT hN.1 j J₀
  rw [product_eq] at hi hv
  obtain ⟨hi',he'⟩ := chart_power J₀ hn hi
  exact ⟨hi',he'.trans_le (hv.trans hN.2)⟩

theorem Based.scalable (h : Based C D) (hd : 2 ≤ d) :
    Scalable D (fun y => field y ⟨0,by omega⟩) := by
  intro c hc
  have hb (l : ℕ) := both d n hc (Spatial.length_pos l) (pow_pos (Spatial.length_pos l) 3)
  choose m P hP using hb
  let A : Spatial.Sequence :=
    ⟨m,fun l => (P l).width,fun l => (P l).count,fun l => (P l).pos⟩
  have hu (l) : c*(1/(m l:ℝ)) ≤ 1/8 := (hP l).2.1
  refine ⟨A,fun i => ((P i.1).upper i.2).trans
    ((P i.1).small.trans (by norm_num)),?_,?_,?_⟩
  · intro i
    exact (scaled (P i.1) hc (hu i.1)).upper i.2 |>.trans ((hu i.1).trans (by norm_num))
  · exact A.read_of_error h.measurable (field_measurable _)
      (fun l => h.sample hd (P l) (hP l).1)
  · refine (A.scale hc).read_of_error (h.measurable.const_mul _)
      (field_measurable _) (fun l => ?_)
    have he := h.sample hd (scaled (P l) hc (hu l)) (hP l).2
    dsimp only [scaled] at he
    rw [mul_comm (c^2) (Spatial.length l)] at he
    simp only [mul_assoc] at he
    exact he

end State

end Kpz.Headline.Static
