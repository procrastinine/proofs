import Kpz.Fluctuation.FieldSlope
import Kpz.Profile.WaveRoots

/-!
# From waves to real random charges

A subsequence of the L² difference quotients converges almost
everywhere. Taking powers along it recovers the exponential of
the limiting charge. Modulus one then gives reality of the charge.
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

open Kpz.ModeExclusion.Quantum

variable {Z : ℕ → Hs d} {F : Window d L}

variable {A B : Operator d}

open MeasureTheory WeakDual
open scoped IsMulCommutative ENNReal CompactlySupported

variable {V : Space d ≃ₗᵢ[ℂ] Space d}

variable {M : ℕ → ℕ} (hb : Located b) (hL : Sized L)

lemma random_unit (d : ℕ) [NeZero d] :
    ⇑(random d (unitVec d)) =ᵐ[fieldLaw d] fun _ => 1 := by
  filter_upwards [random_test_ae (vacuum d)] with ω h
  exact h.trans (asFunction_one_apply d ω)

def phase (x : Space d) (ω : Points d) := Complex.exp (Complex.I * random d x ω)

def RealVector (x : Space d) : Prop :=
  ∀ᵐ ω ∂fieldLaw d, (random d x ω).im = 0

lemma exponential_limit {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (x : Lp ℂ 2 μ) (y : ℕ → Lp ℂ 2 μ) (f : ℝ → Ω → ℂ)
    (h : Tendsto y atTop (𝓝 (Complex.I • x)))
    (hy : ∀ n : ℕ, ⇑(y n) =ᵐ[μ] fun ω => (n:ℂ)*(f (1/n) ω - 1))
    (hp : ∀ t : ℝ, ∀ ω, ∀ n : ℕ, f (n*t) ω = f t ω ^ n) :
    (fun ω => Complex.exp (Complex.I * x ω)) =ᵐ[μ] f 1 := by
  obtain ⟨m,hm,hc⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  filter_upwards [hc,Lp.coeFn_smul Complex.I x,ae_all_iff.mpr hy] with ω hω h₁ h₂
  have hh : Tendsto (fun i => (m i:ℂ) * (f (1/m i) ω-1)) atTop
      (𝓝 (Complex.I * x ω)) := by
    change Tendsto (fun i => y (m i) ω) atTop (𝓝 ((Complex.I • x) ω)) at hω
    rw [h₁] at hω
    exact hω.congr fun i => h₂ (m i)
  have hr := root_limit (z:=fun i => f (1/m i) ω) hm.tendsto_atTop hh
  apply tendsto_nhds_unique hr
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hm.tendsto_atTop.eventually (eventually_ne_atTop 0)] with i hi
  rw [← hp,one_div,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hi)]

namespace Pulse

theorem exp_linear (p : Pulse d L) :
    phase (linear hb p) =ᵐ[fieldLaw d] character hb hL p 1 := by
  let y (n : ℕ) := random d (realize d (spinTest hb hL p (1/n)))
  let z := random d (unitVec d)
  let w := random d (linear hb p)
  have h : Tendsto (fun n : ℕ => (n:ℂ) • (y n-z)) atTop (𝓝 (Complex.I • w)) := by
    have ht := ((random d).continuous.tendsto _).comp (slope hb hL p)
    simp only [Function.comp_def,map_smul,map_sub] at ht
    exact ht
  have he (n : ℕ) : ⇑((n:ℂ) • (y n-z)) =ᵐ[fieldLaw d]
      fun ω => (n:ℂ) * (character hb hL p (1/n) ω - 1) := by
    filter_upwards [Lp.coeFn_smul (n:ℂ) (y n-z),Lp.coeFn_sub (y n) z,
      random_test_ae (spinTest hb hL p (1/n)),random_unit d] with ω h₁ h₂ h₃ h₄
    rw [h₁,Pi.smul_apply,h₂,Pi.sub_apply]
    change (n:ℂ) * (random d (realize d _) ω - random d (unitVec d) ω) = _
    rw [h₃,h₄]
    rfl
  exact exponential_limit w _ (fun t => character hb hL p t) h he (character_pow hb hL p)

include hL in
theorem real_linear (p : Pulse d L) : RealVector (linear hb p) := by
  have hL' : Sized L := hL
  filter_upwards [exp_linear hb hL' p] with ω hω
  have he := congrArg norm hω
  rw [phase,Complex.norm_exp,character_norm,Real.exp_eq_one_iff,Complex.mul_re,
    Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,neg_eq_zero] at he
  exact he

end Pulse

end Kpz.Fluctuation
