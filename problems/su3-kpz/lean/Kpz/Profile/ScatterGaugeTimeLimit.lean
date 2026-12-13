import Kpz.Profile.ScatterGaugeMeshLimit

/-!
# The undisturbed time approximants

Each of the m families carries time 1/m. We compare these individual
pieces with the physical phases before multiplying, so the argument
does not assume convergence of the unwrapped time generators.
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

def oneTime (J : JointRows hS q Q κ) (C : Cutoff) (N ε t : ℝ) (w : ℝ × Ω) :=
  ∑ a : Fin (d-1), t/ε^3 * phaseIntegral J a (N*ε) (unitWeight C d) w

def bandTime (J : JointRows hS q Q κ) (C : Cutoff) (N ε t : ℝ) (w : ℝ × Ω) :=
  t*(N^3*J.band C 1 (ε*N) w)

def freeTime (J : JointRows hS q Q κ) (N t : ℝ) (w : ℝ × Ω) := t*(N^3*J.ω w)

def meanTime (J : JointRows hS q Q κ) (C : Cutoff) (e : Fin m → ℝ) (N : ℝ) (w : ℝ × Ω) :=
  ∑ i, oneTime J C N (e i) (1/m) w

theorem band_limit (J : JointRows hS q Q κ)
    (hh : q.IsHermitian) (ht : trace q = 0) (hq : q ≠ 0)
    (hb : UniformBounds C d B) (he : 0 < ε) (t : ℝ) :
    PhaseLimit κ atTop id (fun N => oneTime J C N ε t) (fun N => bandTime J C N ε t) := by
  refine (PhaseLimit.sum fun a => (mesh_limit J hh ht hq hb a he (t/ε^3)).symm).congr
    (.of_forall fun _ => rfl) ?_
  filter_upwards [(tendsto_id.atTop_mul_const he).eventually_ge_atTop 8] with N hN
  funext w
  rw [id_eq] at hN
  rw [←Finset.mul_sum,grid_identity J hb hN,bandTime,mul_comm ε N]
  field_simp

variable [NeZero (d-1)] {J : JointRows hS q Q κ}

lemma band_estimate {A D : ℝ} (h : J.VectorApproximation C B 1 A D)
    (he : 0 < ε) (hu : ε < 1/4) (ht : |t| ≤ 1) (hn : ε^(-A) ≤ N) :
    PhaseEstimate κ N (bandTime J C N ε t) (freeTime J N t) (4*D*ε^(1/3:ℝ)) := by
  have hl : 1 ≤ 1*ε^(-(1/32:ℝ)) := by
    rw [one_mul,Real.rpow_neg_eq_inv_rpow]
    exact one_le_rpow ((one_le_inv₀ he).mpr (by linarith)) (by norm_num)
  have hh := h.vector he hu hn (show |(0:ℝ)| ≤ 1*ε^(-(1/32:ℝ)) by positivity) (ht.trans hl)
  have hm : Measurable (freeTime J N t) := (J.frequency.const_mul _).const_mul _
  have hm' : Measurable (bandTime J C N ε t) :=
    ((J.measurable_band C 1 (ε*N)).const_mul _).const_mul _
  have h₁ : J.dynamics N 0 t = signalPhase (freeTime J N t) := by
    ext1 w
    simp [JointRows.dynamics,signalPhase,freeTime]
  have h₂ : J.bandDynamics C N ε 0 t = signalPhase (bandTime J C N ε t) := by
    ext1 w
    simp [JointRows.bandDynamics,signalPhase,bandTime]
  rw [h₁,h₂] at hh
  exact (PhaseEstimate.mk hm hm' hh.1 hh.2.1).symm

theorem single_time (hJ : J.Physical) (hP : S.h = swapM)
    (hh : q.IsHermitian) (ht : trace q = 0) (hq : q ≠ 0)
    (hb : UniformBounds C d B) (hm : 1 ≤ m) (i : Fin m) :
    PhaseLimit κ ((𝓝[>] (0:ℝ)).curry atTop) Prod.snd
      (fun z => oneTime J C z.2 (cutoffs m z.1 i) (1/m))
      (fun z => freeTime J z.2 (1/m)) := by
  obtain ⟨A,_,h⟩ := hJ.current_vectors hP hh ht hq hb
  obtain ⟨D,_,hD⟩ := h 1 zero_le_one
  refine PhaseLimit.trans (g := fun z => bandTime J C z.2 (cutoffs m z.1 i) (1/m)) ?_ ?_
  · intro δ hδ
    rw [eventually_curry_iff]
    filter_upwards [cutoffs_ok hm] with η hη
    exact band_limit J hh ht hq hb (hη.pos i) (1/m) δ hδ
  refine PhaseLimit.of_bound (A := fun z => 4*D*(cutoffs m z.1 i)^(1/3:ℝ)) ?_ ?_
  · have he : Tendsto Prod.fst ((𝓝[>] (0:ℝ)).curry (atTop : Filter ℝ)) (𝓝[>] 0) :=
      tendsto_fst.mono_left curry_le_prod
    have h₁ := ((width_limit hm i).comp he).mono_right nhdsWithin_le_nhds
    simpa [Real.zero_rpow (by norm_num : (1/3:ℝ) ≠ 0)] using
      (h₁.rpow_const (p := (1/3:ℝ)) (Or.inr (by norm_num))).const_mul (4*D)
  rw [eventually_curry_iff]
  filter_upwards [cutoffs_ok hm] with η hη
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have h₁ : |1/(m:ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le zero_lt_one hm' |>.trans_eq one_div_one
  filter_upwards [eventually_ge_atTop ((cutoffs m η i)^(-A))] with N hN
  exact band_estimate hD (hη.pos i) ((hη.small i).trans_lt (hη.limit.trans_lt (by norm_num))) h₁ hN

theorem time_limit (hJ : J.Physical) (hP : S.h = swapM)
    (hh : q.IsHermitian) (ht : trace q = 0) (hq : q ≠ 0) (C : Cutoff) :
    PhaseLimit κ stages lattice
      (fun z => meanTime J C (widths z) (lattice z)) (fun z => freeTime J (lattice z) 1) := by
  obtain ⟨B,hb⟩ := uniform_bounds C (NeZero.one_le : 1 ≤ d)
  intro δ hδ
  rw [stages,eventually_curry_iff]
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m from hm)
  have he := PhaseLimit.sum (single_time hJ hP hh ht hq hb hm)
  refine he.congr (.of_forall fun _ => rfl) (.of_forall fun z => ?_) δ hδ
  funext w
  simp only [freeTime,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,lattice]
  field_simp

end Kpz.Profile.Gauge.Shear
