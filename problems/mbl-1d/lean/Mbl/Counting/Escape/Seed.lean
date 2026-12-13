module

public import Mbl.Counting.Escape.Sliding
public import Mbl.Counting.Escape.Tightness
public import Mbl.Counting.Record

/-!
# From a retained integer transfer to permanent spin memory

The threshold R is expressed in standard deviations of the on-site
charge. If one unit of net transfer is c such deviations, a transfer
index k is in range exactly when |ck| ≤ R. For an up-spin count at
infinite temperature the one-site standard deviation is 1/2, so c = 2.

The zero–one hypothesis below concerns the mass left in the limiting
distribution. It is separate from the Hilbert-space representation
and the finite measurement estimates.
-/

@[expose] public section

noncomputable section

namespace Mbl.Counting.Escape

open Finset MeasureTheory Filter Mbl.Limits
open Mbl.LateTime (mean mean_finsetSum)
open scoped Topology InnerProductSpace

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {D : Dynamics E} {e : ℤ → E} {p : ℝ → ℤ → ℝ} {c R : ℝ}

/-- Finite transfer range after converting the integer count to units
of the one-site standard deviation. -/
def standardBand (c R : ℝ) : Finset ℤ :=
  if 0 ≤ R then band ⌊R/c⌋₊ else ∅

theorem mem_standardBand (hc : 0 < c) (k : ℤ) :
    k ∈ standardBand c R ↔ |c * (k : ℝ)| ≤ R := by
  unfold standardBand
  split
  next hR =>
    have he : k ∈ band ⌊R/c⌋₊ ↔ k.natAbs ≤ ⌊R/c⌋₊ := by
      rw [band,mem_Icc]
      omega
    rw [he,Nat.le_floor_iff (div_nonneg hR hc.le),le_div_iff₀ hc,
      abs_mul,abs_of_pos hc,mul_comm]
    have hr : (k.natAbs : ℝ) = |(k : ℝ)| := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    rw [hr]
  next hR =>
    exact iff_of_false (notMem_empty _) (fun h => hR ((abs_nonneg _).trans h))

theorem standardBand_mul (hc : 0 < c) (k : ℕ) : standardBand c (k*c) = band k := by
  unfold standardBand
  rw [ite_eq_left (by positivity : 0 ≤ (k : ℝ)*c),mul_div_cancel_right₀ _ hc.ne',
    Nat.floor_natCast]

/-- The probability of a standardized transfer in [−R,R] sampled
with the triangular time window. -/
def sampled (p : ℝ → ℤ → ℝ) (c T R : ℝ) :=
  triangular (event p (standardBand c R)) T

namespace Law

variable (h : Law D e p)

include h

/-- The limiting probability in any fixed range is a finite sum of
projection coefficients. -/
theorem sampled_limit (c R : ℝ) :
    Tendsto (fun T => sampled p c T R) atTop
      (𝓝 (∑ k ∈ standardBand c R, g D e k)) :=
  h.triangular_event _

/-- Any strictly positive upper limit already forces a positive
limiting probability of zero transfer. -/
theorem return_of_limsup (hs : 0 < limsup (fun T => sampled p c T R) atTop) :
    0 < g D e 0 := by
  rw [(h.sampled_limit c R).limsup_eq] at hs
  exact h.mass_pos_iff.mp (hs.trans_le (h.sum_le_mass _))

/-- Any threshold below the full retained mass is exceeded on all
sufficiently late observation windows in some fixed finite range. -/
theorem high_windows (hc : 0 < c) {a : ℝ} (ha : a < mass D e) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ T in atTop, a < sampled p c T R := by
  have ht : Tendsto (fun F : Finset ℤ => ∑ k ∈ F, g D e k) atTop (𝓝 (mass D e)) :=
    h.summable.hasSum
  obtain ⟨F,hF⟩ := (ht.eventually_const_lt ha).exists
  obtain ⟨k,hk⟩ := within_band F
  refine ⟨k*c,by positivity,(h.sampled_limit _ _).eventually_const_lt ?_⟩
  rw [standardBand_mul hc]
  exact hF.trans_le (sum_le_sum_of_subset_of_nonneg hk (fun i _ _ => h.g_nonneg i))

variable {B m : ℝ} {M : ℝ → ℝ}
    (hc : 0 < c) (hB : 0 ≤ B) (hB₂ : 2 ≤ B^2)
    (hw : ∀ᶠ T in atTop, Retention.Window.{u} B (sampled p c T) (M T))
    (hM : Tendsto M atTop (𝓝 m))

include hc hB hB₂ hw hM in
/-- When the retained mass exceeds one half, no dichotomy assumption
is needed for permanent spin memory. -/
theorem spin_of_mass (ha : 1/2 < mass D e) : 0 < m := by
  obtain ⟨a,ha₁,ha₂⟩ := exists_between ha
  obtain ⟨R,hR,hp⟩ := h.high_windows hc ha₂
  exact Retention.record hB hB₂ hR (sub_pos.mpr ha₁) hw hM
    (hp.frequently.mono fun _ ht => by linarith)

variable (h₀₁ : mass D e = 0 ∨ mass D e = 1)

include h₀₁ in
/-- Full limiting mass follows from a fixed-range seed under the
zero–one hypothesis. -/
theorem full_of_limsup (hs : 0 < limsup (fun T => sampled p c T R) atTop) :
    mass D e = 1 :=
  h₀₁.resolve_left (h.mass_pos_iff.mpr (h.return_of_limsup hs)).ne'

include hc hB hB₂ hw hM h₀₁ in
/-- Any positive fixed-range seed implies tightness at every time and
positive limiting spin memory, given the zero–one law and the joint
two-measurement experiments. -/
theorem seed (hs : 0 < limsup (fun T => sampled p c T R) atTop) : Tight p ∧ 0 < m := by
  have hh := h.full_of_limsup h₀₁ hs
  exact ⟨h.tight_iff.mpr hh,h.spin_of_mass hc hB hB₂ hw hM (by rw [hh]; norm_num)⟩

include hc hB hB₂ hw hM h₀₁ in
/-- Either the law is tight and the limiting memory is positive, or
the probability of every finite transfer range tends to zero uniformly
over the starting time of the observation window. -/
theorem dichotomy :
    (Tight p ∧ 0 < m) ∨
      ∀ R : ℝ, Tendsto (fun T => ⨆ u : ℝ, moving (event p (standardBand c R)) u T)
        atTop (𝓝 0) := by
  rcases h₀₁ with h₀ | h₁
  · exact Or.inr fun R => h.sup_moving_escape (h.mass_zero_iff.mp h₀) _
  · exact Or.inl ⟨h.tight_iff.mpr h₁,h.spin_of_mass hc hB hB₂ hw hM (by rw [h₁]; norm_num)⟩

end Law

end Mbl.Counting.Escape
