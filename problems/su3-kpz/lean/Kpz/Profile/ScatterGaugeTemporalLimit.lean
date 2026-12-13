import Kpz.Profile.ScatterGaugeTemporalOrder
import Kpz.Profile.ScatterGaugeTemporalShift
import Kpz.Profile.ScatterGaugePhaseLimit

/-!
# Deterministic spatial translation from the sheared time law

The signed increment on the time approximants has the same cut limit
as a spatial phase. The comparison holds at every fixed shear and
for every conserved generator of the defining representation.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open scoped ProbabilityTheory NNReal ComplexConjugate
namespace Kpz.Profile.Gauge.Shear
open Scatter Scatter.Cell Cut Contact Contact.Scales Optical

variable {d n m : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {ε η N M T u x t k s B : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
  {C : Cutoff} {a : Fin (d-1)} {p : Place}
  {e : Fin m → ℝ} {i : Fin m}

def speed (a : Fin (d-1)) (s : ℝ) := varianceRatio d (height a) * (-4*s*(6/d))

lemma speed_sum (hd : 2 ≤ d) (s : ℝ) : ∑ a : Fin (d-1), speed a s = -4*s := by
  simp only [speed,←Finset.sum_mul,sum_heights hd]
  field_simp

lemma width_limit (hm : 1 ≤ m) (i : Fin m) :
    Tendsto (fun η => cutoffs m η i) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,(cutoffs_ok hm).mono fun _ h => h.pos i⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    nhdsWithin_le_nhds ((cutoffs_ok hm).mono fun _ h => (h.pos i).le)
    ((cutoffs_ok hm).mono fun _ h => h.small i)

lemma coefficient_limit (C : Cutoff) (a : Fin (d-1)) (hs : |s| ≤ 1) :
    Tendsto (fun z : Stage => coefficient C a (widths z) (lattice z) s) stages
      (𝓝 (speed a s)) := by
  refine iterated (u := fun _ => speed a s) tendsto_const_nhds ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  refine iterated (u := fun η => (∑ i, varianceRatio d (height a)*
    moment C d (cutoffs m η i) s)/(m:ℝ)) ?_ ?_
  · have ht := (tendsto_finsetSum Finset.univ fun i : Fin m => fun _ =>
      ((moment_limit C d hs).comp (width_limit hm i)).const_mul
        (varianceRatio d (height a))).div_const (m:ℝ)
    have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m from hm)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_div_cancel_left₀ _ hm'.ne'] at ht
    exact ht
  filter_upwards [cutoffs_ok hm] with η f
  exact (tendsto_finsetSum Finset.univ fun i => fun _ =>
    (component_limit C a (f.pos i) ((f.small i).trans f.limit) hs).comp
      (tendsto_id.atTop_mul_const (f.pos i))).div_const (m:ℝ)

lemma linear_limit (C : Cutoff) (a : Fin (d-1)) (hs : |s| ≤ 1)
    (κ : Kernel ℝ Ω) [IsMarkovKernel κ] :
    PhaseLimit κ stages lattice
      (fun z => chordShift (lattice z) (coefficient C a (widths z) (lattice z) s))
      (fun z => linearShift (lattice z) (speed a s)) := by
  let b (z : Stage) := coefficient C a (widths z) (lattice z) s
  refine PhaseLimit.of_zones (A := fun T z =>
    (2*(|b z| *(T/lattice z^2)+|speed a s-b z|))^2) ?_ ?_
  · intro T _
    have hb : Tendsto b stages (𝓝 (speed a s)) := coefficient_limit C a hs
    have ht := (tendsto_const_nhds (x := T)).div_atTop
      ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp lattice_limit)
    simpa using (((hb.abs.mul ht).add (hb.const_sub (speed a s)).abs).const_mul 2).pow 2
  intro T ht
  filter_upwards [lattice_limit.eventually (eventually_gt_atTop 0),
    ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp lattice_limit).eventually_ge_atTop T]
    with z hn hx
  exact offset_estimate κ _ _ hn ht hx

lemma angular_limit (C : Cutoff) (a : Fin (d-1)) (hs : |s| ≤ 1) (j : Fin n)
    (J : JointRows hS (S.V.T j) (normalizedProbe (S.V.T j)) κ) :
    PhaseLimit κ stages lattice
      (fun z => angular J C a (widths z) (lattice z) s)
      (fun z => linearShift (lattice z) (speed a s)) := by
  obtain ⟨B,hB⟩ : ∃ B, Envelope C d B := residual_bound C d
  refine PhaseLimit.trans ?_ (linear_limit C a hs κ)
  refine PhaseLimit.of_zones (A := fun T z => reference.real univ^2*
    shearError n z.1 (timeScale a) (timeMass a B) z.2.1 T) ?_ ?_
  · intro T _
    simpa using (shear_error_limit n (timeScale a) (timeMass a B) T).const_mul
      (reference.real univ^2)
  intro T ht
  filter_upwards [stage_ok d] with z hz
  exact chord_error a hz.1 hB hs hz.2.1 hz.2.2 j J ht

def shearPhase (J : JointRows hS q Q κ) (C : Cutoff) (e : Fin m → ℝ)
    (N s : ℝ) (w : ℝ × Ω) :=
  ∑ a : Fin (d-1), angular J C a e N s w

theorem translation_limit (C : Cutoff) (hs : |s| ≤ 1) (j : Fin n)
    (J : JointRows hS (S.V.T j) (normalizedProbe (S.V.T j)) κ) :
    PhaseLimit κ stages lattice
      (fun z => shearPhase J C (widths z) (lattice z) s)
      (fun z => linearShift (lattice z) (-4*s)) := by
  refine (PhaseLimit.sum (fun a => angular_limit C a hs j J)).congr
    (.of_forall fun _ => rfl) (.of_forall fun z => ?_)
  funext w
  simp only [linearShift,Finset.sum_neg_distrib,←Finset.sum_mul,speed_sum S.two_le]

end Kpz.Profile.Gauge.Shear
