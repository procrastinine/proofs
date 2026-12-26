import Kpz.Fluctuation.FieldEstimate

/-!
# Removing the temporal cutoff on a linear field

For fixed cutoff the continuum row integral acts strongly. The
comparison with physical time is uniform in the interval length.
First let the lattice scale diverge and then send the cutoff to zero.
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

variable [NeZero (d-1)]

theorem temporal_limit (hJ : J.Physical) (hP : S.h = swapM)
    (hh : q.IsHermitian) (ht : trace q = 0) (hq : q ≠ 0) (C : Cutoff) (t : ℝ) :
    PhaseLimit κ ((𝓝[>] (0:ℝ)).curry atTop) Prod.snd
      (fun z => oneTime J C z.2 z.1 t) (fun z => freeTime J z.2 t) := by
  obtain ⟨B,hb⟩ := uniform_bounds C (NeZero.one_le : 1 ≤ d)
  obtain ⟨A,_,h⟩ := hJ.band_approximation hP hh ht hq C
  obtain ⟨D,_,hD⟩ := h |t| (abs_nonneg _)
  refine PhaseLimit.trans (g := fun z => bandTime J C z.2 z.1 t) ?_ ?_
  · intro δ hδ
    rw [eventually_curry_iff]
    filter_upwards [self_mem_nhdsWithin] with ε he
    exact band_limit J hh ht hq hb (show 0 < ε from he) t δ hδ
  refine PhaseLimit.of_bound (A := fun z => D*z.1^(1/3:ℝ)) ?_ ?_
  · have he : Tendsto Prod.fst ((𝓝[>] (0:ℝ)).curry (atTop : Filter ℝ)) (𝓝 0) :=
      (tendsto_fst.mono_left curry_le_prod).mono_right nhdsWithin_le_nhds
    simpa [Real.zero_rpow (by norm_num : (1/3:ℝ) ≠ 0)] using
      (he.rpow_const (p := (1/3:ℝ)) (Or.inr (by norm_num))).const_mul D
  rw [eventually_curry_iff]
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))] with ε he hu
  change 0 < ε at he
  change ε < 1/4 at hu
  have hr : 1 ≤ ε^(-(1/32:ℝ)) := by
    rw [Real.rpow_neg_eq_inv_rpow]
    exact Real.one_le_rpow ((one_le_inv₀ he).mpr (by linarith)) (by norm_num)
  filter_upwards [eventually_ge_atTop (ε^(-A))] with N hn
  have hb := hD ε he hu N hn 0 t (by positivity) (le_mul_of_one_le_right (abs_nonneg _) hr)
  have h₁ : J.dynamics N 0 t = signalPhase (freeTime J N t) := by
    ext1 w; simp [JointRows.dynamics,signalPhase,freeTime]
  have h₂ : J.bandDynamics C N ε 0 t = signalPhase (bandTime J C N ε t) := by
    ext1 w; simp [JointRows.bandDynamics,signalPhase,bandTime]
  rw [h₁,h₂] at hb
  have hm : Measurable (freeTime J N t) := (J.frequency.const_mul _).const_mul _
  have hm' : Measurable (bandTime J C N ε t) :=
    ((J.measurable_band C 1 (ε*N)).const_mul _).const_mul _
  exact (PhaseEstimate.mk hm hm' hb.1 hb.2).symm

theorem left_approximation (hJ : J.Physical) (hP : S.h = swapM)
    (hh : q.IsHermitian) (ht : trace q = 0) (hq : q ≠ 0) (C : Cutoff) (t : ℝ)
    (hL : Sized L) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ Y, Inside J.spectrum Y ∧ Strong Y ∧
      Multiplies J.spectrum (fun N => signalPhase (oneTime J C N ε t))
        (field Q (leftStart L) L) Y ∧
      ∀ᶠ N in atTop, ‖physical d t N (field Q (leftStart L) L N)-Y N‖ < δ := by
  have ha := temporal_limit hJ hP hh ht hq C t (δ^2/8) (by positivity)
  rw [eventually_curry_iff] at ha
  have hx := left_inside J.spectrum L
  have hX := strong_field (located_left hL) hL J.traceless
  filter_upwards [ha,self_mem_nhdsWithin] with ε hε he
  obtain ⟨Y,hy,hY,hg⟩ := oneTime_preserves hJ C (show 0 < ε from he) t _ hx hX
  refine ⟨Y,hy,hY,hg,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually hε] with N hn
  have hu : PhaseEstimate κ N (freeTime J N t) (oneTime J C N ε t) (δ^2/8) := hn.symm
  have hv := field_estimate (time_inside hJ t hx) hy (time_multiplies hJ t hx)
    hg N hu.integrable
  exact lt_of_pow_lt_pow_left₀ 2 hδ.le
    (hv.trans_lt (by linarith [hu.bound,sq_pos_of_pos hδ]))

theorem left_physical (hJ : J.Physical) (hP : S.h = swapM)
    (hh : q.IsHermitian) (ht : trace q = 0) (hq : q ≠ 0) (t : ℝ) (hL : Sized L) :
    Strong (fun N => physical d t N (field Q (leftStart L) L N)) := by
  refine Strong.close fun δ hδ => ?_
  obtain ⟨_,Y,_,hY,_,h₁⟩ :=
    (left_approximation hJ hP hh ht hq smoothCutoff t hL hδ).exists
  exact ⟨Y,hY,h₁⟩

end Kpz.Fluctuation
