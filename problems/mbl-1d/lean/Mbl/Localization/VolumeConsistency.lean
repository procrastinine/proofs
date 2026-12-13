module

public import Mbl.Localization.VolumeMode
public import Mbl.Localization.SharpSpin

/-!
# Consistency of the localized mode in all nested intervals

Fix a site on the line. Compare any two nested intervals through that
site which coincide out to radius R. Their chosen modes, extended by
zero, differ by an amount exponentially small in R. One event certifies
all of these comparisons together with spin memory and eigenbasis
polarization in every interval.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Finset Matrix MeasureTheory
open scoped ENNReal

open Mbl.Probability

namespace Extension

section

variable {I J K : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K]

omit [Fintype K] in
theorem insert_difference (e : I ↪ J) (f : J ↪ K) (u : I → ℝ) (v : J → ℝ) (j : K) :
    (insertVec f (insertVec e u - v) j : ℝ) =
      insertVec (e.trans f) u j - insertVec f v j := by
  by_cases hj : j ∈ Set.range f
  · obtain ⟨k, rfl⟩ := hj
    rw [insertVec_self, insertVec_self, Pi.sub_apply]
    simp only [insertVec, Function.Embedding.trans_apply, f.injective.eq_iff,
      RCLike.ofReal_real_eq_id, id_eq]
  · have hn : j ∉ Set.range (e.trans f) := by
      rintro ⟨k, hk⟩
      exact hj ⟨e k, hk⟩
    rw [insertVec_zero _ _ hj, insertVec_zero _ _ hn, insertVec_zero _ _ hj, sub_zero]

/-- Compare two volumes by using a third volume common to both. -/
theorem common_core (e : I ↪ J) (f : J ↪ K)
    {u : I → ℝ} {v : J → ℝ} {w : K → ℝ} {δ : ℝ}
    (hu : ∑ j, (insertVec e u j - v j) ^ 2 ≤ δ ^ 2)
    (hv : ∑ j, (insertVec (e.trans f) u j - w j) ^ 2 ≤ δ ^ 2) :
    ∑ j, (insertVec f v j - w j) ^ 2 ≤ (2 * δ) ^ 2 := by
  have ht : ∑ j, (insertVec (e.trans f) u j - insertVec f v j : ℝ) ^ 2 ≤ δ ^ 2 := by
    simp_rw [← insert_difference e f u v, insert_norm]
    exact hu
  have hh (j : K) : (insertVec f v j - w j) ^ 2 ≤
      2 * (insertVec (e.trans f) u j - insertVec f v j : ℝ) ^ 2 +
      2 * (insertVec (e.trans f) u j - w j) ^ 2 := by
    nlinarith [sq_nonneg (2 * insertVec (e.trans f) u j - insertVec f v j - w j)]
  refine (Finset.sum_le_sum fun j _ => hh j).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  linarith

end

variable {A : Matrix ℤ ℤ ℝ} {i a b c d : ℤ} {x : ℤ → ℝ}
    {M ρ β s ε g : ℝ} {R : ℕ}

/-- Stability under any further growth of the volume outside a fixed
neighborhood. The exponent does not depend on the lengths compared. -/
theorem Certified.nested_modes (ha : Background A g)
    (h : Certified ha.hermitian i M (g ^ (ε / 16)) x)
    (hm : ∀ j, |A j j + x j| ≤ M) (hg : 0 < g) (hε : 0 < ε) (hw : Weak M ρ β s ε g)
    (hq : g ^ (1 - ε) ≤ 1 / 17)
    (hst : Finset.Icc a b ⊆ Finset.Icc c d)
    (hc : ∀ j ∈ Finset.Icc c d, distance id i j ≤ R → j ∈ Finset.Icc a b)
    {u : Finset.Icc a b} (hu : (u : ℤ) = i) :
    ∑ j, (insertVec (inclusion hst) (siteMode ha.hermitian x (Finset.Icc a b) u) j -
      siteMode ha.hermitian x (Finset.Icc c d) (inclusion hst u) j) ^ 2 ≤
      (200 * (g ^ (1 - 2 * ε)) ^ (R + 1)) ^ 2 := by
  let S := Finset.Icc a b
  let T := Finset.Icc c d
  let C := Finset.Icc (max a (i - R)) (min b (i + R))
  have hcs : C ⊆ S := Finset.Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hct : C ⊆ T := hcs.trans hst
  have hn : Fintype.card C ≤ 2 * (R + 1) := by
    unfold C
    rw [Fintype.card_coe, Int.card_Icc]
    omega
  have hs (j : ℤ) (hj : j ∈ S) (hd : distance id i j ≤ R) : j ∈ C := by
    simp only [S, C, Finset.mem_Icc, distance, id_eq] at hj hd ⊢
    omega
  have ht (j : ℤ) (hj : j ∈ T) (hd : distance id i j ≤ R) : j ∈ C :=
    hs j (hc j hj hd) hd
  let u' : C := ⟨i, hs i (hu ▸ u.prop) (by simp)⟩
  have heu : inclusion hcs u' = u := Subtype.ext hu.symm
  have hev : inclusion hct u' = inclusion hst u := Subtype.ext hu.symm
  have hloc := h.centered ha hm hg hε hw
  have h1 := h.core_mode ha hm hg hε hw hq hcs hs hn (u := u') rfl
    (hloc.geometric _ rfl (basis ha.hermitian x S))
  have h2 := h.core_mode ha hm hg hε hw hq hct ht hn (u := u') rfl
    (hloc.geometric _ rfl (basis ha.hermitian x T))
  rw [heu] at h1
  rw [hev] at h2
  rw [show (200 : ℝ) = 2 * 100 by norm_num, mul_assoc]
  exact common_core (inclusion hcs) (inclusion hst) h1 h2

/-- All finite restrictions admit one choice of mode at the center
obeying the tail, sign and compatibility estimates. -/
structure Consistent (ha : A.IsHermitian) (x : ℤ → ℝ) (i : ℤ) (q r : ℝ) : Prop where
  spin : AllSpins A x i q
  mode : ∀ a b : ℤ, ∀ u : Finset.Icc a b, (u : ℤ) = i →
    let S := Finset.Icc a b
    let v := siteMode ha x S u
    (∑ j, v j ^ 2 = 1) ∧ 1 / 2 < v u ∧
      (∃ E : ℝ, sampled A S x *ᵥ v = E • v) ∧
      ∀ R : ℕ, ∑ j ∈ Finset.univ \ window (distance (sites S) u) R, |v j| ≤
        4 * q ^ (R + 1) / (1 - q)
  compare : ∀ (a b c d : ℤ) (hst : Finset.Icc a b ⊆ Finset.Icc c d)
    (u : Finset.Icc a b), (u : ℤ) = i → ∀ R : ℕ,
    (∀ j ∈ Finset.Icc c d, distance id i j ≤ R → j ∈ Finset.Icc a b) →
    ∑ j, (insertVec (inclusion hst) (siteMode ha x (Finset.Icc a b) u) j -
      siteMode ha x (Finset.Icc c d) (inclusion hst u) j) ^ 2 ≤ (200 * r ^ (R + 1)) ^ 2

theorem Certified.consistent (ha : Background A g)
    (h : Certified ha.hermitian i M (g ^ (ε / 16)) x)
    (hm : ∀ j, |A j j + x j| ≤ M) (hg : 0 < g) (hε : 0 < ε) (hw : Weak M ρ β s ε g)
    (hq : g ^ (1 - ε) ≤ 1 / 17) :
    Consistent ha.hermitian x i (g ^ (1 - ε)) (g ^ (1 - 2 * ε)) := by
  have he := h.centered ha hm hg hε hw
  refine ⟨he.all_spins ha (by positivity) (by linarith), ?_,
    fun _ _ _ _ hst _ hu _ hc => h.nested_modes ha hm hg hε hw hq hst hc hu⟩
  intro a b u hu
  let U := basis ha.hermitian x (Finset.Icc a b)
  have ht := he.geometric u hu U
  have hl := ht.small (sites _).injective (by positivity) (by linarith)
  refine ⟨U.oriented_unit u, U.oriented_center u hl, ⟨_, U.oriented_eigen u⟩, fun R => ?_⟩
  simp only [siteMode, Modes.oriented_abs]
  exact ht.absolute_tail (sites _).injective (by positivity) (by linarith) R

variable {μ : Measure (ℤ → ℝ)} [IsProbabilityMeasure μ]

/-- One local-spin event works simultaneously for every interval,
every time, every truncation and every nested volume comparison. -/
theorem volume_consistency (ha : Background A g)
    (hμ : ∀ j, ConditionalBound μ j (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 < s) (hsβ : s < β) (hβ : β ≤ 1)
    (hM : 0 ≤ M) (hg : 0 < g) (hε : 0 < ε) (hw : Weak M ρ β s ε g)
    (hb : g ^ (ε * s * β / 32) < 1) (hq : g ^ (1 - ε) ≤ 1 / 17)
    (hm : ∀ᵐ y ∂μ, ∀ j, |A j j + y j| ≤ M) (i : ℤ) :
    let r := g ^ (ε * s * β / 32)
    μ {x | ¬ Consistent ha.hermitian x i (g ^ (1 - ε)) (g ^ (1 - 2 * ε))} ≤
      ENNReal.ofReal (2 * r / (1 - r)) := by
  refine (measure_mono_ae ?_).trans (certified_measure ha.hermitian hμ hρ hs hsβ hβ
    hM hg hε hw hb i)
  refine hm.mono fun y hy hn he => hn ?_
  exact Certified.consistent ha he hy hg hε hw hq

end Extension

end Mbl.Localization
