module

public import Quench.Three.Spin.ThreeSusceptibility

/-!
# Sub-contact bounds at three colours

After normalization by the full-square susceptibility, a spin
average in a small block has a second moment bounded by an inverse
power strictly below the dimension two. The comparison is uniform
over comparable rectangles and all observation scales.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic

open Real Filter Topology SpinTorus FK Spectral

variable {N n m j : ℕ} {u γ ζ B K : ℝ} {f : Colour → ℝ}

theorem exponents (hu : 1+4*π/15 < u) :
    ∃ γ ζ : ℝ, 1 < γ ∧ 4*π/15 < ζ ∧ ζ+γ = u :=
  ⟨(1+u-4*π/15)/2, (u-1+4*π/15)/2, by linarith, by linarith, by ring⟩

theorem exists_exponent : ∃ u : ℝ, 1+4*π/15 < u ∧ u < 2 :=
  ⟨1.85, by linarith [pi_lt_d2], by norm_num⟩

theorem rectangle (hg : 1 < γ) (hz : 4*π/15 < ζ) (hK : 0 < K) (hB : 0 < B) :
    ∃ U : ℝ, 0 < U ∧ ∀ (f : Colour → ℝ) (N : ℕ), 0 < N →
      Sparse.Usable (meanSpin normalization f) γ K N →
      ∀ (n m j : ℕ) (c : ℝ), 0 < c →
        c*N ≤ (↑(min n m):ℝ) → (↑(max n m):ℝ) ≤ B*N →
        0 < j → j ≤ n → j ≤ m →
        moment normalization f n m j ≤
          exp (B/c) * U * ((N:ℝ)/j)^(ζ+γ) * meanSpin normalization f N := by
  obtain ⟨W,hw,h⟩ := power hz
  have h₁ : 0 < ζ := (show 0 < 4*π/15 by positivity).trans hz
  have h₂ : 0 < max K (W * B^(ζ+γ)) := lt_of_lt_of_le hK (le_max_left _ _)
  refine ⟨W * B^ζ * max K (W * B^(ζ+γ)), by positivity,
    fun f N hN hR n m j c hc hl hu hj hn hm => ?_⟩
  have he := (h f).uniform calibrated hw.le h₁.le (by linarith) hR hN hj hn hm hc hl hu
  rwa [show penalty Colour = 1 by norm_num [penalty,q,Colour],one_mul] at he

theorem below_contact (hu : 1+4*π/15 < u) (hu' : u < 2) (hB : 0 < B) :
    ∃ γ : ℝ, 1 < γ ∧ u < 2 ∧
      ∀ K : ℝ, 0 < K → ∃ U : ℝ, 0 < U ∧
        ∀ (f : Colour → ℝ) (N : ℕ), 0 < N →
        Sparse.Usable (meanSpin normalization f) γ K N →
        ∀ (n m j : ℕ) (c : ℝ), 0 < c →
          c*N ≤ (↑(min n m):ℝ) → (↑(max n m):ℝ) ≤ B*N →
          0 < j → j ≤ n → j ≤ m →
          moment normalization f n m j ≤
            exp (B/c) * U * ((N:ℝ)/j)^u * meanSpin normalization f N := by
  obtain ⟨γ,ζ,hg,hz,rfl⟩ := exponents hu
  exact ⟨γ,hg,hu',fun _ hK => rectangle hg hz hK hB⟩

/-- There is an unbounded set of even lengths where all block sizes
are covered at once. There is no scaling-limit hypothesis. -/
theorem frequent (hf : ∑ i, f i = 0) (hv : spinVariance f = 1)
    (hu : 1+4*π/15 < u) (hu' : u < 2) (hB : 0 < B) :
    ∃ U : ℝ, 0 < U ∧ ∃ᶠ N : ℕ in atTop, Even N ∧
      ∀ (n m j : ℕ) (c : ℝ), 0 < c →
        c*N ≤ (↑(min n m):ℝ) → (↑(max n m):ℝ) ≤ B*N →
        0 < j → j ≤ n → j ≤ m →
        moment normalization f n m j ≤
          exp (B/c) * U * ((N:ℝ)/j)^u * meanSpin normalization f N := by
  obtain ⟨γ,hg,_,h⟩ := below_contact hu hu' hB
  obtain ⟨K,hK,hR⟩ := even_records hf hv hg
  obtain ⟨U,hU,h'⟩ := h K hK
  exact ⟨U,hU,(hR.and_eventually (eventually_gt_atTop 0)).mono fun n hn =>
    ⟨hn.1.1,h' f n hn.2 hn.1.2⟩⟩

end Quench.Potts.Three.Magnetic
