module

public import Mbl.Localization.IntervalCore

/-!
# A local certificate for arbitrary exteriors

Outside one event determined by at most three times the separation
plus one fields, the correlation bound holds simultaneously for every
real or complex enlargement. Only the rows near the two tested sites
need to be unchanged. There is no bound on the Hamiltonian among the
new sites, and no hypothesis on the new level spacings.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Matrix Finset

namespace Extension

variable {A : Matrix ℤ ℤ ℝ} {S : Finset ℤ} {i k a b : ℤ}
    {g M η Λ : ℝ} {x : ℤ → ℝ}

/-- Only the fields in the stated neighborhood are bounded. -/
def BoundedNear (A : Matrix ℤ ℤ ℝ) (x : ℤ → ℝ) (i k : ℤ) (M : ℝ) :=
  ∀ j ∈ neighborhood i k, |A j j + x j| ≤ M

/-- Exponential rate for the correlator in an arbitrary exterior. -/
def remoteRate (M η g : ℝ) := growth M η ^ 4 * g

theorem BoundedNear.slice (hm : BoundedNear A x i k M)
    (hl : a ∈ leftEnds i k) (hr : b ∈ rightEnds i k) :
    let S := Finset.Icc a b
    DiagonalBound (Extension.slice A S) (x ∘ sites S) M :=
  fun j => hm j (core_subset hl hr j.prop)

theorem Good.regular {ha : Background A g}
    (h : Good ha.hermitian i k M η x) (hm : BoundedNear A x i k M)
    (hg : 0 < g) (hg' : g ≤ 1) (hl : a ∈ leftEnds i k) (hr : b ∈ rightEnds i k) :
    let S := Finset.Icc a b
    Regular (modeBasis (slice_hermitian ha.hermitian S) (x ∘ sites S))
      (η ^ Fintype.card S) :=
  regular_of_product _ (ha.hopping hg.le _) hg' (hm.slice hl hr) (h a hl b hr)

/-- Sites in a finite core that are at least as far from both tested
sites as the tested sites are from each other. -/
def remoteSites (S : Finset ℤ) (i k : ℤ) :=
  Finset.univ.filter fun j : S =>
    span i k ≤ distance id i j ∧ span i k ≤ distance id k j

theorem mem_remote {j : S} : j ∈ remoteSites S i k ↔
    span i k ≤ distance id i j ∧ span i k ≤ distance id k j := by
  simp [remoteSites]

variable {J 𝕜 : Type*} [Fintype J] [DecidableEq J] [RCLike 𝕜]
    {G : Matrix J J 𝕜}

/-- The same good field sample works for every choice of contact changes
and every extension by a finite real or complex quantum system. -/
theorem Good.enlargement (ha : Background A g)
    (h : Good ha.hermitian i k M η x) (hik : i < k) (hm : BoundedNear A x i k M)
    (hg : 0 < g) (hg' : g ≤ 1) (hη : 0 < η) (hη' : η ≤ 1)
    (hl : a ∈ leftEnds i k) (hr : b ∈ rightEnds i k)
    {u v : Finset.Icc a b} (hu : (u : ℤ) = i) (hv : (v : ℤ) = k)
    {e : Finset.Icc a b ↪ J} (hΛ : 0 ≤ Λ)
    (hb : Boundary e (sampled A (Finset.Icc a b) x) G
      (remoteSites (Finset.Icc a b) i k) Λ) (V : Frame G) :
    V.overlap (e u) (e v) ≤ (1 + 2 * Λ) * remoteRate M η g ^ span i k := by
  let S := Finset.Icc a b
  have hz := h.regular (ha := ha) hm hg hg' hl hr
  have hp := ha.path_slice S
  have hm' := hm.slice hl hr
  have hM : 0 ≤ M := (abs_nonneg _).trans (hm' u)
  have hd : span i k ≤ distance (sites S) u v := by
    change span i k ≤ distance id (u : ℤ) (v : ℤ)
    rw [hu, hv]
    simp only [span, distance, id_eq]
    omega
  have hs (j : S) (hj : j ∈ remoteSites S i k) :
      span i k ≤ distance (sites S) u j ∧ span i k ≤ distance (sites S) v j := by
    change span i k ≤ distance id (u : ℤ) j ∧ span i k ≤ distance id (v : ℤ) j
    rw [hu, hv]
    exact mem_remote.mp hj
  refine (Regular.remote_geometric hz hη hη' (ha.hopping hg.le S) (hp.oneStep u)
    (hp.oneStep v) hg hg' hm' (distance_self _ _) (distance_self _ _) hd hs hΛ hb V).trans ?_
  rw [remoteRate, mul_pow, ← pow_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (growth_one hM hη hη') (core_size hik hl hr))
    (by positivity)) (by positivity)

end Extension

end Mbl.Localization
