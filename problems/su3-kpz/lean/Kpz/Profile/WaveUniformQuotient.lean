module

public import Kpz.Profile.WaveUniformSample
public import Kpz.Profile.WaveUniformTrack
public import Kpz.Profile.WaveUniformColumn
public import Mathlib.Probability.Moments.SubGaussian

/-!
# Centred transport on the quotient spaces

A log length in a fixed direction has a sub-Gaussian fluctuation.
Its drift changes when the direction is a covector. We use this
description only on basis vectors, since summing their squared
lengths gives the full squared Frobenius norm. For a reversed
segment the two Frobenius norms exchange places.
-/

@[expose] public section

noncomputable section

open Matrix Real Set MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Kpz.Profile.UniformColour.Certificate.Angular

variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} {n k : ℕ}
  {F : Factor ν n} {A : Ξ → SquareMatrix n} {m t c r : ℝ}

/-- The drift of the log length can vary by column, since the
quotients need not all have the same dimension. -/
def Directions (ν : Measure Ξ) (A : Ξ → SquareMatrix n) (c r : ℝ) : Prop :=
  ∀ j, ∃ (X : Ξ → ℝ) (q : ℝ≥0) (b : ℝ), (q:ℝ) ≤ c ∧ b ≤ r ∧
    HasSubgaussianMGF X q ν ∧ ∀ᵐ ξ ∂ν, colLength (A ξ) j = exp (X ξ + b)

def ColumnSquare (ν : Measure Ξ) (A : Ξ → SquareMatrix n) (a : ℝ) : Prop :=
  ∀ j, Integrable (fun ξ => colLength (A ξ) j ^ 2) ν ∧
    (∫ ξ, colLength (A ξ) j ^ 2 ∂ν) ≤ exp a

lemma Directions.square (h : Directions ν A c r) : ColumnSquare ν A (2*c + 2*r) := by
  intro j
  obtain ⟨X,q,b,hq,hb,hX,he⟩ := h j
  have he' : (fun ξ => colLength (A ξ) j ^ 2) =ᵐ[ν] (fun ξ => exp (2*X ξ) * exp (2*b)) := by
    filter_upwards [he] with ξ hξ
    rw [hξ,sq,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  refine ⟨((hX.integrable_exp_mul 2).mul_const _).congr he'.symm,?_⟩
  rw [integral_congr_ae he',integral_mul_const]
  have hh := mul_le_mul_of_nonneg_right (hX.mgf_le 2) (Real.exp_pos (2*b)).le
  refine hh.trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [hq,hb]

variable [IsProbabilityMeasure ν]

theorem ColumnSquare.law (h : ColumnSquare ν A c) (F : Factor ν n) (hn : 0 < n)
    {φ : ℝ → ℝ} (hm : Measurable φ) (hp : ∀ x, 0 ≤ φ x)
    (he : ∀ᵐ ξ ∂ν, ∑ i : Fin n, φ (logarithms (F.value ξ) i.val) = ∑ i, colLength (A ξ) i ^ 2) :
    Integrable φ (F.law hn : Measure ℝ) ∧
      (∫ x, φ x ∂(F.law hn : Measure ℝ)) ≤ exp c := by
  have hi (j : Fin n) (_ : j ∈ Finset.univ) := (h j).1
  obtain ⟨hi',hb⟩ := F.law_sum_mono hn hm hp (integrable_finsetSum _ hi)
    (he.mono fun _ he' => he'.le)
  refine ⟨hi',hb.trans ?_⟩
  rw [integral_finsetSum _ hi,div_le_iff₀ (by positivity)]
  exact (Finset.sum_le_card_nsmul Finset.univ _ _ (fun i _ => (h i).2)).trans_eq
    (by rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm])

def Direct (ν : Measure Ξ) (A : Ξ → SquareMatrix n) (c : ℝ) (k : ℕ) : Prop :=
  ColumnSquare ν A (2*c) ∧ ColumnSquare ν (fun ξ => (A ξ)⁻¹ᴴ) (2*c + 2*(2*(k-1:ℝ)*c))

omit [IsProbabilityMeasure ν] in
lemma direct_of_directions (hf : Directions ν A c 0)
    (hb : Directions ν (fun ξ => (A ξ)⁻¹ᴴ) c (2*(k-1:ℝ)*c)) : Direct ν A c k :=
  ⟨by simpa only [mul_zero,add_zero] using hf.square,hb.square⟩

/-- In a rank-one discretization, the direction at the start of a
quotient follows the volume ratio at rank p. A covector follows the
ratio at the complementary rank n−p−q, where q is the quotient size.
Both use the same accumulated clock. -/
def Driven (ν : Measure Ξ) (A : Ξ → SquareMatrix n) (t : ℝ) (k : ℕ) : Prop :=
  ∀ j, ∃ p q : ℕ, q ≤ k ∧ p+q ≤ n ∧
    RankOne.Path ν n p (n-2*(p:ℝ)-1)
      (fun ξ => colLength (A ξ) j ^ 2) t ∧
    RankOne.Path ν n (n-(p:ℝ)-q) (-(n-2*(p:ℝ)-1))
      (fun ξ => colLength (A ξ)⁻¹ᴴ j ^ 2) t

open RankOne in
omit [IsProbabilityMeasure ν] in
/-- Orthogonal projection on the two quotient spaces realizes the
forward columns and the inverse adjoint columns, respectively. -/
theorem Driven.of_tracks (h : ∀ j : Fin n, ∃ (p q r : ℕ) (V : Ξ → PairFrame n p)
    (W : Ξ → PairFrame n r) (G H : Ξ → SquareMatrix n),
    q ≤ k ∧ p+q+r = n ∧
    Track ν V (n-2*(p:ℝ)-1) G t ∧ Track ν W (-(n-2*(p:ℝ)-1)) H t ∧
    (∀ᵐ ξ ∂ν, Projected V (n-2*(p:ℝ)-1) G t A j ξ) ∧
    (∀ᵐ ξ ∂ν, Projected W (-(n-2*(p:ℝ)-1)) H t (fun ξ => (A ξ)⁻¹ᴴ) j ξ)) :
    Driven ν A t k := by
  intro j
  obtain ⟨p,q,r,V,W,G,H,hq,he,hu,hv,ha,hb⟩ := h j
  refine ⟨p,q,hq,by omega,hu.column ha,?_⟩
  have hl : (p:ℝ)+q+r=n := by exact_mod_cast he
  rw [show (n:ℝ)-p-q=r by linarith only [hl]]
  exact hv.column hb

theorem Driven.direct (h : Driven ν A t k) (ht : 0 ≤ t) : Direct ν A t k := by
  constructor
  · intro j
    obtain ⟨p,q,_,_,h₁,_⟩ := h j
    obtain ⟨_,hi,he⟩ := h₁.estimate
    exact ⟨hi,he.trans_eq (by congr 1; ring)⟩
  intro j
  obtain ⟨p,q,hq,_,_,h₂⟩ := h j
  obtain ⟨_,hi,he⟩ := h₂.estimate
  refine ⟨hi,he.trans (Real.exp_le_exp.mpr ?_)⟩
  linarith only [mul_le_mul_of_nonneg_right (show (q:ℝ) ≤ k by exact_mod_cast hq) ht]

def Segment (F : Factor ν n) (m : ℝ) : Prop :=
  ∃ (t : ℝ) (k : ℕ), 0 ≤ t ∧ 10*t ≤ m ∧ 1 ≤ k ∧ (k:ℝ)*m ≤ n + m ∧
    (Direct ν F.value (t/n) k ∨ Direct ν (fun ξ => (F.value ξ)⁻¹) (t/n) k)

private lemma segment_width (hn : 0 < n) (hm : m ≤ (n:ℝ)/100)
    (ht : 10*t ≤ m) (hw : (k:ℝ)*m ≤ n+m) : (k:ℝ)*(t/n) ≤ 0.101 := by
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg k),hw,hm]

private lemma prices {a b : ℝ} (hc : 0 ≤ c) (hk : 1 ≤ k) (he : (k:ℝ)*c ≤ 0.101)
    (ha : a = 2*c) (hb : b = 2*c + 2*(2*(k-1:ℝ)*c)) :
    0 ≤ a ∧ 0 ≤ b ∧ a+b ≤ 0.404 := by
  subst a b
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hp : 0 ≤ (k:ℝ) - 1 := sub_nonneg.mpr hk'
  exact ⟨by positivity,by positivity,by linarith only [he]⟩

theorem Segment.block (h : Segment F m) (hn : 0 < n) (hm : m ≤ (n:ℝ)/100) :
    ∃ a b : ℝ, Block (F.law hn) a b := by
  obtain ⟨t,k,hs,ht,hk,hw,hd⟩ := h
  have h₀ := segment_width hn hm ht hw
  obtain ⟨h₁,h₂,h₃⟩ := prices (by positivity) hk h₀ rfl rfl
  rcases hd with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · obtain ⟨hi,hb⟩ := hu.law F hn (φ := fun x => exp (2*x)) (by fun_prop)
      (fun _ => (Real.exp_pos _).le) (F.invertible.mono fun _ ha => columns_forward_sq ha)
    obtain ⟨hj,hc⟩ := hv.law F hn (φ := fun x => exp (-(2*x))) (by fun_prop)
      (fun _ => (Real.exp_pos _).le) (F.invertible.mono fun _ ha => columns_backward_sq ha)
    exact ⟨_,_,h₁,h₂,h₃,hi,hj,hb,hc⟩
  obtain ⟨hj,hc⟩ := hu.law F hn (φ := fun x => exp (-(2*x))) (by fun_prop)
    (fun _ => (Real.exp_pos _).le) (F.invertible.mono fun _ ha =>
      (columns_backward_sq ha).trans (adjoint_square _))
  obtain ⟨hi,hb⟩ := hv.law F hn (φ := fun x => exp (2*x)) (by fun_prop)
    (fun _ => (Real.exp_pos _).le) (F.invertible.mono fun ξ ha => by
      rw [Matrix.nonsing_inv_nonsing_inv (F.value ξ) (isUnit_iff_ne_zero.mpr ha),adjoint_square]
      exact columns_forward_sq ha)
  exact ⟨_,_,h₂,h₁,by rwa [add_comm],hi,hj,hb,hc⟩

end Kpz.Profile.UniformColour.Certificate.Angular
