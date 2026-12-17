import Kpz.ModeExclusion.PulseTime
import Kpz.Profile.ScatterMomentSelect

/-!
# A single spin direction on the common row law

Each register and each block length is allowed to vary with N.
The estimate depends only on the averaging length k, the physical
time and the position of the coarse cutoff.
-/
noncomputable section

open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell Kpz.Profile.Gauge
open scoped ProbabilityTheory NNReal ComplexConjugate

open scoped InnerProductSpace
open Finset
namespace Kpz.ModeExclusion.Quantum

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
    {f g : ℝ × Ω → ℂ} {N x y t a : ℝ}
variable {d n : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {ε η K H L δ u v A : ℝ}
  {C : Cutoff} {B : ℝ} {hb : UniformBounds C d B}
  {J : JointRows hS q Q κ}
variable {D : ChargeSpectrum Q κ} {w z : Hs d} {c : ℂ}
    {T R : Hs d →L[ℂ] Hs d} 
open Poisson
variable {X : Type} {i : Fin n} {idx : X → RowIndex d × Bool}
    {v₀ : X → ℝ} {active : Set X}
variable [MeasurableSpace X] {r : ℝ≥0} {ν : Measure X} [IsProbabilityMeasure ν]
    {F : ℝ × Ω → X → ℂ} {m j : ℕ}

open JointRows
variable [NeZero (d-1)] {R W N₀ H₀ L₀ : ℝ} {τ : ℝ≥0}

variable {s : ℝ} {P : ℕ}


def spinLaw (d : ℕ) (hb : 1 ≤ B) (s t : ℝ) := Cell.law d hb (s^68)⁻¹ 0 t

def ensemble (hS : IsDefiningSU S) (C : Cutoff) (hs : 4 < s) (N t : ℝ) :=
  spinWord hS C (by positivity : 0 < (s^68)⁻¹) N t

def testError (hS : IsDefiningSU S) (hb : UniformBounds C d B) (hs : 4 < s)
    (N t : ℝ) (k : ℕ) (z : Hs d) :=
  let ρ := spinLaw d hb.one s t
  ∫ b, (ensemble hS C hs N t).motion N t (spread k z) b ∂sampleLaw ρ.mass ρ.normalize

def testBound (S : Kpz.LaxFamily.Setting n d) (s N : ℝ) (k : ℕ) :=
  8*S.V.cT*N^2*(s^66)⁻¹*(N^2/k)

structure Component (hS : IsDefiningSU S) (hb : UniformBounds C d B) (hs : 4 < s)
    (N t : ℝ) (k : ℕ) (i : Fin n) : Prop where
  site : ∀ l, testError hS hb hs N t k (sitePulse (S.V.T i) l) ≤ testBound S s N k
  auxiliary : ∀ {a b : ℕ} (ha : a < d) (ha₁ : 1 ≤ a), 1 ≤ b →
    testError hS hb hs N t k (spinCut hS (exteriorRectangle ha.le b) ha.le ha₁ 0 i) ≤
      testBound S s N k
  spin : ∀ τ : ℝ≥0, ((s^68)^7)⁻¹ ≤ (τ:ℝ) → τ ≤ 1 →
    let ρ := spinLaw d hb.one s t
    (ensemble hS C hs N t).SpinBound ρ.normalize k N (τ*ρ.mass) i
      (τ*s*(N^2/k))

set_option maxRecDepth 4096
variable {J₁ : JointRows hS (S.V.T i) Q κ}

lemma GridScale.motion (g : GridScale P s N N₀ m j)
    (hJ : J₁.Physical) {f : ℝ × Ω → ℂ}
    (hz : CutSignal J₁.spectrum ((Real.sqrt S.V.cT:ℝ):ℂ) z f)
    (hh : J₁.VectorTheory hb H δ A) (hp : 72*68*A ≤ P)
    (hw : LatticeTest J₁ C B H₀ L₀ N₀ (s^68)⁻¹)
    (hL : 2+|t|+|t| ≤ L)
    (hs : costFactor A H L H₀*((1+P)*7)^7 ≤ s) :
    testError hS hb g.scale N t (m*j) z ≤ testBound S s N (m*j) := by
  have hv := g.large
  have hu : s^68 ≤ (s^68)^72 :=
    le_self_pow₀ (by linarith) (by decide : (72:ℕ) ≠ 0)
  have hr : Reference J₁ hb H δ A ((s^68)^72) N :=
    ⟨hh,hv.trans_le hu,(g.fine_bound hp).trans g.ordered⟩
  have hτ : ((s^68)^7)⁻¹ ≤ ((1:ℝ≥0):ℝ) := by
    rw [NNReal.coe_one]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hx := g.relative hh hp hw hL hs hτ le_rfl
  rw [NNReal.coe_one,one_mul,one_mul] at hx
  have he := motion_window hJ hz hr.scale (hr.window hv hu) t m j
  rw [Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt S.cV_pos.le] at he
  refine he.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2*N^2))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) S.cV_pos.le)).trans_eq ?_)
  unfold testBound
  ring

theorem GridScale.component (g : GridScale P s N N₀ m j)
    (hJ : J₁.Physical) (hh : J₁.VectorTheory hb H δ A) (hp : 72*68*A ≤ P)
    (hw : LatticeTest J₁ C B H₀ L₀ N₀ (s^68)⁻¹)
    (hL : 2+|t|+|t| ≤ L)
    (hs : costFactor A H L H₀*((1+P)*7)^7 ≤ s)
    (ht : 0 < t) (hW : 0 ≤ W) (hc : spinConstant S H₀ W t ≤ s)
    (hwave : ∀ τ : ℝ≥0, ((s^68)^7)⁻¹ ≤ (τ:ℝ) → τ ≤ 1 →
      ∃ R : ℝ, 0 < R ∧ R^3 = τ*t*N^3 ∧ R ≤ (1+t)*N ∧ ∀ y, wave (S.V.T i) R y ≤ W) :
    Component hS hb g.scale N t (m*j) i := by
  refine ⟨fun l => g.motion hJ (interval_signal J₁ l) hh hp hw hL hs,?_,?_⟩
  · intro a b ha ha₁ hb'
    obtain ⟨_,hz⟩ := register_signal J₁ ha ha₁ hb'
    exact g.motion hJ hz hh hp hw hL hs
  intro τ hτ hτ' ρ
  have hv := g.large
  have hu : s^68 ≤ (s^68)^72 :=
    le_self_pow₀ (by linarith) (by decide : (72:ℕ) ≠ 0)
  have hR : Reference J₁ hb H δ A ((s^68)^72) N :=
    ⟨hh,hv.trans_le hu,(g.fine_bound hp).trans g.ordered⟩
  have h₁ := hR.window hv hu
  obtain ⟨R,hr,hr',hu',hw'⟩ := hwave τ hτ hτ'
  have h₂ := spin_window hR.scale h₁ hw.herm hw.nonzero hw.traceless
    hw.constants hr hr' hw' m j
  exact h₂.mono (wave_rate ht h₁.scale (by linarith [g.scale]) hw.constants.one
    hW hr' hu' (by positivity : 0 ≤ ((m*j:ℕ):ℝ)) (g.relative hh hp hw hL hs hτ hτ') hc)

end Kpz.ModeExclusion.Quantum
