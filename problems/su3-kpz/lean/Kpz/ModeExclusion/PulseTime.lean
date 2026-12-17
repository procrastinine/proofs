import Kpz.ModeExclusion.PulseCoarse

/-!
# Uniform short-time wave bounds for the spin components

The wave estimate is needed at time τtN³ with t fixed and τ up
to one. For any fixed window, the smallest τ is strictly positive,
so the required lattice resolution can be taken uniformly in τ.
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


omit [NeZero (d-1)] in
lemma wave_time {p : ℝ} (hw : BoundedWaves q W) (ht : 0 < t) (hp : 0 < p) :
    ∀ᶠ N : ℝ in atTop, ∀ τ : ℝ≥0, p ≤ τ → τ ≤ 1 →
      ∃ R : ℝ, 0 < R ∧ R^3 = τ*t*N^3 ∧ R ≤ (1+t)*N ∧ ∀ y, wave q R y ≤ W := by
  obtain ⟨c,hc⟩ := eventually_atTop.mp hw
  have h : Tendsto (fun N : ℝ => p*t*N^3) atTop atTop :=
    (tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).const_mul_atTop (by positivity)
  filter_upwards [h.eventually (eventually_ge_atTop ((max c 1)^3)),eventually_gt_atTop (0:ℝ)]
    with N hN hn τ h₁ h₂
  let R := (τ*t*N^3)^(1/3:ℝ)
  have ht₁ : 0 < (τ:ℝ) := hp.trans_le h₁
  have ht₂ : (τ:ℝ) ≤ 1 := by exact_mod_cast h₂
  have hr : 0 < R := by unfold R; positivity
  have he : R^3 = τ*t*N^3 := by
    unfold R
    rw [←Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hu : R ≤ (1+t)*N := by
    rw [←pow_le_pow_iff_left₀ hr.le (by positivity) (by decide : (3:ℕ) ≠ 0),he,mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (mul_le_of_le_one_left ht.le ht₂).trans
      ((le_add_of_nonneg_left zero_le_one).trans
        (le_self_pow₀ (by linarith : 1 ≤ 1+t) (by decide : (3:ℕ) ≠ 0)))
  refine ⟨R,hr,he,hu,hc R ((le_max_left _ (1:ℝ)).trans ?_)⟩
  rw [←pow_le_pow_iff_left₀ (by have := le_max_right c 1;linarith) hr.le
    (by decide : (3:ℕ) ≠ 0),he]
  exact hN.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ ht.le) (by positivity))

def spinConstant (S : Kpz.LaxFamily.Setting n d) (H W t : ℝ) :=
  2*S.V.cT*(H*|t| + 2*t*(1+t)*W + 4)

omit [NeZero d] [NeZero (d-1)] in
lemma wave_rate {b e : ℝ} (ht : 0 < t) (hn : 0 < N) (hs : 1 ≤ s) (hh : 1 ≤ H₀)
    (hw : 0 ≤ W) (he : R^3 = τ*t*N^3) (hu : R ≤ (1+t)*N) (ha : 0 ≤ e)
    (hb : b ≤ (τ:ℝ)*(s^66)⁻¹*(N^2/e)) (hc : spinConstant S H₀ W t ≤ s) :
    2*S.V.cT*((τ*(H₀*|t| *N^4*(s^68)⁻¹)+2*R^4*W)*e⁻¹/N^2+4*b) ≤
      τ*s*(N^2/e) := by
  have h₁ : R^4 ≤ (τ:ℝ)*t*(1+t)*N^4 := by
    rw [show R^4 = R^3*R by ring,he]
    exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq (by ring)
  have h₂ : (s^68)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hs)
  have h₃ : (s^66)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hs)
  have h₄ : (τ:ℝ)*(H₀*|t| *N^4*(s^68)⁻¹)+2*R^4*W ≤
      (τ:ℝ)*(H₀*|t| *N^4)+2*((τ:ℝ)*t*(1+t)*N^4)*W := by
    exact add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (by positivity) h₂) τ.coe_nonneg)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (by norm_num)) hw)
  have h₅ := hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right τ.coe_nonneg h₃) (show 0 ≤ N^2/e by positivity))
  refine (mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₄ (inv_nonneg.mpr ha)) (sq_nonneg N))
    (mul_le_mul_of_nonneg_left h₅ (by norm_num : (0:ℝ) ≤ 4)))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) S.cV_pos.le)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc τ.coe_nonneg)
    (show 0 ≤ N^2/e by positivity))
  unfold spinConstant
  rw [div_eq_mul_inv,div_eq_mul_inv (N^2)]
  exact le_of_eq (by field_simp)

end Kpz.ModeExclusion.Quantum
