module

public import Kpz.Profile.WaveUniformProduct

/-!
# Angular energies and the number of blocks

The two energies correspond to the shifts by plus and minus half
a step on the semicircle. Their difference is the exact rational
kernel. Their sum determines how many ranks of each flag are used.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory

namespace Kpz.Profile.UniformColour.Certificate.Angular

variable {l t θ R H x r : ℝ} {w : Weights}

def branch (l θ t : ℝ) := (1-l*t)/(1-2*cos θ*t+t^2)^2

private lemma branch_lower (θ : ℝ) (ht : |t| ≤ 1/500) :
    0.996 ≤ 1-2*cos θ*t+t^2 := by
  have h := mul_le_mul (abs_cos_le_one θ) ht (abs_nonneg _) zero_le_one
  rw [← abs_mul] at h
  linarith only [(abs_le.mp h).2,sq_nonneg t]

lemma branch_bounds (θ : ℝ) (hl : |l| ≤ 1/200) (ht : |t| ≤ 1/500) :
    branch l θ t ∈ Icc (0:ℝ) 1.01 := by
  have h := mul_le_mul hl ht (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at h
  have hp := branch_lower θ ht
  have h₀ := (by norm_num : (0:ℝ) < 0.996).trans_le hp
  unfold branch
  refine ⟨div_nonneg (by linarith only [(abs_le.mp h).2]) (sq_nonneg _),?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith only [(abs_le.mp h).1,pow_le_pow_left₀ (by norm_num) hp 2]

lemma branch_sub (l θ : ℝ) (ht : |t| ≤ 1/500) :
    sin θ^3 * (branch l θ t - branch l θ (-t)) = 2*t * kernel l θ t := by
  have h₁ := (by norm_num : (0:ℝ) < 0.996).trans_le (branch_lower θ ht)
  have h₂ := (by norm_num : (0:ℝ) < 0.996).trans_le
    (branch_lower θ (show |-t| ≤ 1/500 by rwa [abs_neg]))
  have he : denominator θ t =
      (1-2*cos θ*t+t^2)^2*(1-2*cos θ*(-t)+(-t)^2)^2 := by
    unfold denominator beta
    ring
  rw [kernel,he,branch,branch]
  rw [div_sub_div _ _ (sq_pos_of_pos h₁).ne' (sq_pos_of_pos h₂).ne',← mul_div_assoc,← mul_div_assoc]
  congr 1
  unfold numerator
  ring

/-- A step of size H*r has two spectral arguments. -/
def edge (R H x θ r t : ℝ) := (R*sin θ)^2*branch (x/R) θ t/(H*r)

def plus (R H x θ r : ℝ) := edge R H x θ r (H*r*R/2)
def minus (R H x θ r : ℝ) := edge R H x θ r (-(H*r*R/2))

def Weights.energy (w : Weights) (R H x θ : ℝ) :=
  let f := fun r => plus R H x θ r + minus R H x θ r
  w.m*(f w.a+f w.b) + w.k*(f w.c+f w.e)

def Weights.offset (w : Weights) (R H x θ : ℝ) :=
  w.acted (fun r => plus R H x θ r - minus R H x θ r)

def Weights.count (w : Weights) (R H x θ : ℝ) : ℝ :=
  (⌈10*(1+w.energy R H x θ)⌉₊:ℕ)

structure Geometry (R H x : ℝ) : Prop where
  large : 1000 ≤ R
  step : 0 < H
  small : H*R ≤ 1/500
  space : x ∈ Icc (0:ℝ) 5

lemma Geometry.radius (hg : Geometry R H x) : 0 < R := by linarith only [hg.large]

lemma Geometry.ratio (hg : Geometry R H x) : |x/R| ≤ 1/200 := by
  rw [abs_of_nonneg (div_nonneg hg.space.1 hg.radius.le),div_le_iff₀ hg.radius]
  linarith only [hg.space.2,hg.large]

lemma Geometry.angle (hg : Geometry R H x) (hr : r ∈ Ioc (0:ℝ) 2) :
    |H*r*R/2| ≤ 1/500 := by
  have hp := hr.1
  have h₀ := hg.step
  have h₁ := hg.radius
  rw [abs_of_nonneg (by positivity : 0 ≤ H*r*R/2)]
  linarith only [mul_le_mul_of_nonneg_right hr.2 (by positivity : 0 ≤ H*R),hg.small]

lemma Geometry.offset (hg : Geometry R H x) (θ : ℝ) (hw : w.valid) :
    w.offset R H x θ * sin θ = R^3*w.signed (x/R) (H*R) θ := by
  have hs (r : ℝ) (hr : r ∈ Ioc (0:ℝ) 2) :
      (plus R H x θ r - minus R H x θ r)*sin θ = R^3*kernel (x/R) θ (H*R*r/2) := by
    have hp := hr.1
    have h₀ := hg.step
    have ht := branch_sub (x/R) θ (hg.angle hr)
    rw [mul_right_comm H R r]
    unfold plus minus edge
    field_simp
    linear_combination (norm := ring_nf) R^2 * ht
  obtain ⟨_,ha,hb,hc,he⟩ := hw
  unfold Weights.offset Weights.signed Weights.acted
  linear_combination w.m * hs w.a ha - w.m * hs w.b hb + w.k * hs w.c hc - w.k * hs w.e he

lemma Geometry.edge_bounds (hg : Geometry R H x) (θ : ℝ) (hr : r ∈ Ioc (0:ℝ) 2)
    (ht : |t| ≤ 1/500) :
    edge R H x θ r t ∈ Icc (0:ℝ) (1.01 * (R^2/H)*(1/r)) := by
  have h₀ := hg.step
  have hr₀ := hr.1
  obtain ⟨h₁,h₂⟩ := branch_bounds θ hg.ratio ht
  unfold edge
  refine ⟨by positivity,?_⟩
  have hs : (R*sin θ)^2 ≤ R^2 := by
    rw [mul_pow]
    apply mul_le_of_le_one_right (sq_nonneg R)
    linarith only [Real.sin_sq_add_cos_sq θ,sq_nonneg (cos θ)]
  field_simp
  linarith only [mul_le_mul hs h₂ h₁ (sq_nonneg _)]

lemma Geometry.energy (hg : Geometry R H x) (θ : ℝ) (hw : w.valid) :
    w.energy R H x θ ∈ Icc (0:ℝ) (2.02*(R^2/H)*w.mass) := by
  let f := fun r => plus R H x θ r + minus R H x θ r
  have hs (r : ℝ) (hr : r ∈ Ioc (0:ℝ) 2) :
      f r ∈ Icc (0:ℝ) (2.02*(R^2/H)*(1/r)) := by
    have hp := hg.edge_bounds θ hr (hg.angle hr)
    have hq := hg.edge_bounds θ hr (show |-(H*r*R/2)| ≤ 1/500 by rw [abs_neg]; exact hg.angle hr)
    exact ⟨add_nonneg hp.1 hq.1,(add_le_add hp.2 hq.2).trans_eq (by ring)⟩
  obtain ⟨_,ha,hb,hc,he⟩ := hw
  obtain ⟨h₁,h₁'⟩ := hs _ ha
  obtain ⟨h₂,h₂'⟩ := hs _ hb
  obtain ⟨h₃,h₃'⟩ := hs _ hc
  obtain ⟨h₄,h₄'⟩ := hs _ he
  change w.m*(f w.a+f w.b) + w.k*(f w.c+f w.e) ∈ _
  exact ⟨by positivity,(add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add h₁' h₂') (Nat.cast_nonneg w.m))
    (mul_le_mul_of_nonneg_left (add_le_add h₃' h₄') (Nat.cast_nonneg w.k))).trans_eq
      (by unfold Weights.mass; ring)⟩

lemma Weights.one_le_mass (hw : w.valid) : 1 ≤ w.mass := by
  obtain ⟨hm,ha,hb,hc,he⟩ := hw
  have h (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 2) := one_div_le_one_div_of_le hs.1 hs.2
  have ht : (1:ℝ) ≤ w.m+w.k := by exact_mod_cast hm.1
  refine ht.trans ?_
  unfold mass
  exact add_le_add
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith only [h _ ha,h _ hb]))
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith only [h _ hc,h _ he]))

lemma Geometry.count (hg : Geometry R H x) (θ : ℝ) (hw : w.valid) :
    w.count R H x θ ∈ Icc (1:ℝ) (21*R^2/H*w.mass) := by
  have he := hg.energy θ hw
  have h₀ := hg.step
  have hp : 0 ≤ 10*(1+w.energy R H x θ) := by linarith only [he.1]
  refine ⟨(show 1 ≤ 10*(1+w.energy R H x θ) by
    linarith only [he.1]).trans (Nat.le_ceil _),?_⟩
  have ht : H ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_left hg.large h₀.le,hg.small,h₀]
  have hu : 100 ≤ R^2/H := by
    rw [le_div_iff₀ h₀]
    linarith only [pow_le_pow_left₀ (by norm_num) hg.large 2,ht]
  have hv := mul_le_mul hu (Weights.one_le_mass hw) (by norm_num) (by positivity)
  unfold Weights.count
  rw [mul_div_assoc]
  linarith only [Nat.ceil_lt_add_one hp,he.2,hv]

end Kpz.Profile.UniformColour.Certificate.Angular
