import Kpz.ModeExclusion.PulseActive
import Kpz.ModeExclusion.PulseEnsemble

/-!
# Scalar displacement on the physical ensemble

The number of subdivisions depends only on the macroscopic cutoff.
The resulting displacement estimate applies at every lattice resolution
for which the common spin estimates hold.
-/
noncomputable section
open Filter Topology MeasureTheory Real Set
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell Kpz.LaxFamily
open scoped NNReal ENNReal

namespace Kpz.ModeExclusion.Quantum

variable {d n k m : ℕ} {S : Kpz.LaxFamily.Setting n d}
    {N b v ε δ C H B t s : ℝ} {c : Cutoff} {J : ℕ}

open Kpz.ModeExclusion.Poisson Kpz.Fibre
open RectangleModule Kpz.Rows Kpz.Setting
set_option maxRecDepth 4096
variable [NeZero d] [NeZero (d-1)] {hS : IsDefiningSU S}
  {a b₀ : ℕ} {hb : UniformBounds c d B} {hs : 4 < s}


def priceFactor (n : ℕ) (s N : ℝ) (k : ℕ) :=
  (2*n:ℝ)^2 * (n*(s*(N^2/k)))

lemma price_bound (h : ∀ i, Component hS hb hs N t k i)
    (hJ : (2:ℝ)^J ≤ (s^68)^7) :
    let ρ := spinLaw d hb.one s t
    ∀ j ≤ J, Poisson.cost ρ.normalize (fun l => price k N ((ensemble hS c hs N t).spin l))
        (ρ.mass/2^j) ≤ priceFactor n s N k/2^j := by
  intro ρ j hj
  let τ := ((2:ℝ≥0)^j)⁻¹
  have hu : τ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have ht : (τ:ℝ) = ((2:ℝ)^j)⁻¹ := by simp [τ]
  have hl : ((s^68)^7)⁻¹ ≤ (τ:ℝ) := by
    rw [ht]
    exact inv_anti₀ (by positivity) ((pow_le_pow_right₀ (by norm_num) hj).trans hJ)
  have he : (ensemble hS c hs N t).MeasurableFields := spinWord_measurable hS c _ _ _
  have hp := Collection.SpinBound.total he (ν:=ρ.normalize) (r:=τ*ρ.mass)
    (N:=N) (k:=k) (B:=(τ:ℝ)*s*(N^2/k)) (fun i => (h i).spin τ hl hu)
  rw [div_eq_inv_mul]
  refine hp.trans_eq ?_
  rw [ht,priceFactor]
  ring

omit [NeZero d] in
lemma spin_count (w : Cell.Window c d B (s^68)⁻¹ N)
    (h : 16*d*B*(1+|t|)^6 ≤ s^68) :
    ((spinLaw d w.bounds.one s t).mass:ℝ) ≤ (s^68)^7 := by
  have hc := (w.marks 0 t zero_lt_one (le_refl (16*d*B))).count_le
  refine hc.trans ?_
  rw [abs_zero,add_zero,div_inv_eq_mul,mul_pow,←mul_assoc,pow_succ' (s^68) 6]
  exact mul_le_mul_of_nonneg_right h (by positivity)

def displacementBudget (S : Kpz.LaxFamily.Setting n d) (B t s N δ : ℝ) (k m J : ℕ) :=
  oneFactor S B t * (N/√m) * (δ/(s^68)⁻¹) +
    ((J+1)/2 + 3*exp 1/2)*priceFactor n s N k + (n*spinFactor S)^2/2

def displacement (hS : IsDefiningSU S) (hb : UniformBounds c d B)
    (hs : 4 < s) (N t : ℝ) (Y : Hs d) :=
  let ρ := spinLaw d hb.one s t
  ∫ p, ‖observe d ((ensemble hS c hs N t).transform (rows p.1 p.2) Y - Y)‖
    ∂sampleLaw ρ.mass ρ.normalize

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

set_option maxRecDepth 4096
set_option maxHeartbeats 300000 in
theorem combined (R : RectangleModule ι d a b₀)
    (ha : a < d) (ha₁ : 1 ≤ a) (hb₁ : 1 ≤ b₀)
    (hn : halfWidth a b₀ = N)
    (h : ∀ i, Component hS hb hs N t k i)
    (w : Cell.Window c d B (s^68)⁻¹ N) (hd : (d:ℝ) ≤ (s^68)⁻¹*N)
    (ht : 16*d*B*(1+|t|)^6 ≤ s^68) (hJ : (2:ℝ)^J = (s^68)^7)
    (hδ : (s^68)⁻¹ ≤ δ) (hδ' : (s^68)⁻¹ ≤ δ^2)
    (hk : k ≤ δ^4*N^2) (hk₁ : 1 ≤ k) (hm : 1 ≤ m) (L : ℕ) :
    displacement hS hb hs N t (ramp hS R ha₁ ha k m L) ≤
      displacementBudget S B t s N δ k m J := by
  let ρ := spinLaw d hb.one s t
  let G := activeCost S c N (s^68)⁻¹ t δ m
  have h₁ : 0 < δ := w.positive.trans_le hδ
  obtain ⟨hg,hg'⟩ := active_cost w S h₁ m t
  change Integrable G (ρ.normalize : Measure (Cell.Mark d)) at hg
  change (ρ.mass:ℝ)*(∫ p, G p ∂(ρ.normalize : Measure (Cell.Mark d))) ≤ _ at hg'
  have hc : (ρ.mass:ℝ) ≤ 2^J := (spin_count w ht).trans_eq hJ.symm
  have hp := price_bound h hJ.le
  change ∀ j ≤ J, Poisson.cost ρ.normalize (fun l => price k N ((ensemble hS c hs N t).spin l))
    (ρ.mass/2^j) ≤ priceFactor n s N k/2^j at hp
  let A := under (quantumRate c d (s^68)⁻¹ N 0 t)
  let idx := markIndex (d:=d) w.positive N
  let v := fun p : Cell.Mark d => N*rapidity p
  have he (y : Cell.Mark d) (hy : y ∈ A) : 2*rowWidth (idx y).1 ≤ halfWidth a b₀ :=
    (width_control w hd hy).2.2.trans_eq hn.symm
  have hi : Measurable idx := measurable_markIndex d w.positive N
  have hv : Measurable v := measurable_const.mul (measurable_rapidity d)
  have hA : MeasurableSet A := under_measurable (quantumRate_measurable _ _ _ _ _ _)
  have hu (y) : A.indicator
      (fun p => thinCost S (halfWidth a b₀) (rowWidth (idx p).1) (v p) k m) y ≤ G y := by
    change _ ≤ A.indicator (fun p => pulseEnvelope S N (s^68)⁻¹ δ m (rapidity p)) y
    by_cases hy : y ∈ A
    · rw [Set.indicator_of_mem hy,Set.indicator_of_mem hy,hn]
      have hh := width_control w hd hy
      exact thin_envelope S w.scale w.positive hδ hδ' hh.1 hh.2.1 hk hm (rapidity y)
    rw [Set.indicator_of_notMem hy,Set.indicator_of_notMem hy]
  have hb' : ∀ j ≤ J, Poisson.cost ρ.normalize (fun l => price k (halfWidth a b₀)
      ((selected hS idx v A).spin l)) (ρ.mass/2^j) ≤ priceFactor n s N k/2^j := by
    rw [hn]
    exact hp
  have h₃ := scalar_stack hS R ha ha₁ hb₁ (ν:=(ρ.normalize : Measure (Cell.Mark d))) (B:=priceFactor n s N k) (idx:=idx) (v:=v) (active:=A) hi hv hA he hk₁ m L
    ρ.mass J hc hb' (g:=G) hg hu
  exact h₃.trans (add_le_add_left (add_le_add_left hg' _) _)

end Kpz.ModeExclusion.Quantum
