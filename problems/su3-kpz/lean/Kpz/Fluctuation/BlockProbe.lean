import Kpz.Fluctuation.BulkWaves

/-!
# The continuum unit block and its waves

The motion of a fixed interval is a scalar process on the initial
Gaussian space. For integer translates its characters are strong
limits of the block waves in the two-measurement experiment.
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

open MeasureTheory Kpz.ModeExclusion Kpz.ModeExclusion.Counting Kpz.ModeExclusion.Microscopic
open Kpz.ModeExclusion.Microscopic.Interval Kpz.Yangian.Periodic

def unitLength (N : ℕ) := N^2
def gridPoint (i N : ℕ) : ℤ := ↑(i*N^2)

lemma unitLength_limit : Tendsto (scale unitLength) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [scale,unitLength,Nat.cast_pow,div_self (by positivity)]

lemma gridPoint_limit (i : ℕ) : Tendsto (position (gridPoint i)) atTop (𝓝 (i:ℝ)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  unfold position gridPoint
  push_cast
  rw [mul_div_cancel_right₀ _ (by positivity)]

def unitBlock (ht : trace q = 0) : Space d :=
  linearField (located_const 0) ⟨1,unitLength_limit⟩ ht

def fieldBlock (hd : 2 ≤ d) (ht : trace q = 0) (t x : ℝ) :=
  flow hd t (translation d x (unitBlock ht))

def exchangeProcess (hd : 2 ≤ d) (ht : trace q = 0) : Process (Points d) :=
  fun t x => reading (fieldBlock hd ht t x)

lemma unitBlock_real (hh : qᴴ = q) (ht : trace q = 0) : RealVector (unitBlock ht) :=
  (linear_probe (located_const 0) ⟨1,unitLength_limit⟩ hh ht).real

lemma unitBlock_grid (ht : trace q = 0) (i : ℕ) :
    translation d i (unitBlock ht) =
      linearField ⟨_,gridPoint_limit i⟩ ⟨_,unitLength_limit⟩ ht := by
  have hx := strong_field (located_const 0) ⟨1,unitLength_limit⟩ ht
  refine (translation_varying (gridPoint_limit i) hx).trans ?_
  exact Strong.vec_congr _ (strong_field ⟨_,gridPoint_limit i⟩ ⟨_,unitLength_limit⟩ ht)
    fun N => by simp only [field,map_smul,translate_block,zero_add]

def unitPulse (hh : qᴴ = q) (ht : trace q = 0) : Pulse d unitLength :=
  ⟨unitLength,fun _ => le_rfl,1,unitLength_limit,q,hh,ntr_eq_zero_of_trace _ ht⟩

def gridTest (hh : qᴴ = q) (ht : trace q = 0) (i : ℕ) (r : ℝ) :=
  Pulse.spinTest ⟨_,gridPoint_limit i⟩ ⟨_,unitLength_limit⟩
    (Pulse.dilate r (unitPulse hh ht)) 1

lemma gridTest_val (hh : qᴴ = q) (ht : trace q = 0) (i : ℕ) (r : ℝ) (N : ℕ) :
    (gridTest hh ht i r).val N = probeWave q N i r := by
  erw [gridTest,Pulse.spinTest_val]
  change emb (gridPoint i N) (N^2) (wave le_rfl ((r:ℂ) • q) (1/N)) = _
  rw [← wave_rescaled,probeWave]
  apply congrArg (emb (gridPoint i N) (N^2))
  have hs : spinSum (le_refl (N^2)) ((r:ℂ) • q) = (r:ℂ) • Periodic.charge q := by
    simp only [spinSum,Periodic.charge,loc_smul,← Finset.smul_sum]
    rfl
  rw [hs,shortSpin,expI,expI,one_smul,← Complex.coe_smul,smul_comm (N:ℂ)⁻¹ (r:ℂ),
    smul_comm Complex.I (r:ℂ)]

lemma gridTest_phase (hh : qᴴ = q) (ht : trace q = 0) (i : ℕ) (r : ℝ) :
    IsPhase (realize d (gridTest hh ht i r)) ((r:ℂ) • translation d i (unitBlock ht)) := by
  rw [unitBlock_grid]
  refine ⟨(linear_probe ⟨_,gridPoint_limit i⟩ ⟨_,unitLength_limit⟩ hh ht).smul r,
    (random_test_ae _).trans ?_⟩
  have he := Pulse.exp_linear ⟨_,gridPoint_limit i⟩ ⟨_,unitLength_limit⟩
    (Pulse.dilate r (unitPulse hh ht))
  erw [Pulse.linear_dilate] at he
  exact he.symm

theorem wavePair_limit (hd : 2 ≤ d) (hh : qᴴ = q) (ht : trace q = 0)
    (t i j : ℕ) (r : ℝ) :
    Tendsto (fun N => wavePair q N t i j r) atTop
      (𝓝 (∫ ω, phase ((r:ℂ) • (fieldBlock hd ht t i - translation d j (unitBlock ht))) ω
        ∂fieldLaw d)) := by
  have hx := (istest (gridTest hh ht j r)).strong
  have hy := (istest (gridTest hh ht i r)).strong
  have he := phase_pair (flow_substitutes hd t) (gridTest_phase hh ht j r)
    (gridTest_phase hh ht i r)
  rw [map_smul,← smul_sub] at he
  rw [fieldBlock,← he,flow_apply,realize_eq,realize_eq,evolution_vec]
  refine (hx.vec_inner (physical_strong hd t hy)).congr' ?_
  exact .of_forall fun N => by simp only [gridTest_val,wavePair,physical,forward]

end Kpz.Fluctuation
