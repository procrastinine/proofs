module

public import Mbl.Localization.ConsistencyRate

/-!
# One mode in a common core and in larger intervals

The mode in each volume is chosen once from that volume's own
eigenbasis, with a nonnegative entry at the center. Its distance from a
mode in a common truncated interval is bounded at a rate independent
of the number of additional sites.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Matrix Finset

namespace Extension

variable {A : Matrix ℤ ℤ ℝ} {S T : Finset ℤ} {a b i : ℤ} {x : ℤ → ℝ}
    {M ρ β s ε g q : ℝ} {R : ℕ}

/-- A canonical real orthonormal eigenbasis of the sampled restriction. -/
def basis (ha : A.IsHermitian) (x : ℤ → ℝ) (S : Finset ℤ) : Modes (sampled A S x) :=
  modeBasis (slice_hermitian ha S) (x ∘ sites S)

/-- The eigenmode assigned to a particular site of a finite restriction,
chosen nonnegative at that site. -/
def siteMode (ha : A.IsHermitian) (x : ℤ → ℝ) (S : Finset ℤ) (u : S) :=
  (basis ha x S).oriented u

theorem restriction (hst : S ⊆ T) (A : Matrix ℤ ℤ ℝ) (x : ℤ → ℝ) (u v : S) :
    sampled A T x (inclusion hst u) (inclusion hst v) = sampled A S x u v := by
  simp only [sampled, Matrix.add_apply, Matrix.diagonal_apply,
    (inclusion hst).injective.eq_iff]
  rfl

theorem outside_far (hst : S ⊆ T) (hc : ∀ j ∈ T, distance id i j ≤ R → j ∈ S)
    {u : S} (hu : (u : ℤ) = i) :
    outside (inclusion hst) ⊆ Finset.univ \ window (distance (sites T) (inclusion hst u)) R := by
  intro j hj
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun he => ?_⟩
  have ht := mem_window.mp he
  change distance id (u : ℤ) j ≤ R at ht
  rw [hu] at ht
  have hv : (j : ℤ) ∈ S := hc j j.prop ht
  exact (Finset.mem_sdiff.mp hj).2
    (Finset.mem_image.mpr ⟨⟨j, hv⟩, Finset.mem_univ _, Subtype.ext rfl⟩)

theorem far_tail (hst : S ⊆ T) (hc : ∀ j ∈ T, distance id i j ≤ R → j ∈ S)
    {u : S} (hu : (u : ℤ) = i) {V : Modes (sampled A T x)}
    (hv : GeometricAt (sites T) (inclusion hst u) V q) (hq : 0 ≤ q) (hq' : q ≤ 1 / 17) :
    ∑ j ∈ outside (inclusion hst), |V.oriented (inclusion hst u) j| ≤
      4 * q ^ (R + 1) / (1 - q) := by
  simp only [Modes.oriented_abs]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (outside_far hst hc hu)
    (fun _ _ _ => abs_nonneg _)).trans
      (hv.absolute_tail (sites T).injective hq (by linarith) R)

/-- The same small-volume mode approximates all larger-volume modes
that have the given geometric profile at the center. -/
theorem Certified.core_mode (ha : Background A g)
    (h : Certified ha.hermitian i M (g ^ (ε / 16)) x)
    (hm : ∀ j, |A j j + x j| ≤ M) (hg : 0 < g) (hε : 0 < ε) (hw : Weak M ρ β s ε g)
    (hq : g ^ (1 - ε) ≤ 1 / 17)
    (hst : Finset.Icc a b ⊆ T) (hc : ∀ j ∈ T, distance id i j ≤ R → j ∈ Finset.Icc a b)
    (hn : Fintype.card (Finset.Icc a b) ≤ 2 * (R + 1))
    {u : Finset.Icc a b} (hu : (u : ℤ) = i) {V : Modes (sampled A T x)}
    (hv : GeometricAt (sites T) (inclusion hst u) V (g ^ (1 - ε))) :
    ∑ j, (insertVec (inclusion hst) (siteMode ha.hermitian x (Finset.Icc a b) u) j -
        V.oriented (inclusion hst u) j) ^ 2 ≤ (100 * (g ^ (1 - 2 * ε)) ^ (R + 1)) ^ 2 := by
  let S := Finset.Icc a b
  let U := basis ha.hermitian x S
  let q := g ^ (1 - ε)
  have hq' : 0 ≤ q := by unfold q; positivity
  have hd : 0 < 1 - q := by unfold q; linarith
  have ht := far_tail hst hc hu hv hq' hq
  have hold : GeometricAt (sites S) u U q :=
    (h.centered ha hm hg hε hw).geometric u hu U
  have hs : Separated U (gapSize S M (g ^ (ε / 16))) :=
    h.separated ha hm hg hw.one (hu ▸ u.prop)
  have hM := (abs_nonneg _).trans (hm i)
  have hκ := gapSize_pos S hM (show 0 < g ^ (ε / 16) by positivity)
  have hh := (slice_hermitian ha.hermitian S).add (isHermitian_diagonal (x ∘ sites S))
  have hb : Boundary (inclusion hst) (sampled A S x) (sampled A T x) Finset.univ g :=
    ⟨fun j hj => (hj (Finset.mem_univ j)).elim, fun j _ => ha.row_change hg.le hst x j⟩
  have hδ : 0 ≤ 4 * q ^ (R + 1) / (1 - q) := by positivity
  exact (oriented_mode U V hb hh hg.le hw.one (restriction hst A x) ht hκ hs
    (hold.eighth (sites S).injective hq' hq) (hv.eighth (sites T).injective hq' hq)).trans
      (pow_le_pow_left₀ (modeCost_nonneg _ hκ hδ) (modeCost_rate hM hg hε hw hq hn) 2)

end Extension

end Mbl.Localization
