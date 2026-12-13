module

public import Quench.Potts.Torus.SpinRectangle
public import Quench.Three.Spin.ThreeSubcontact

/-!
# Pointwise decay of the three-colour torus spin on record lengths

For any fixed exponent below two and above the threshold from the
vacuum correction, an unbounded sequence of even normalizing lengths
works for every pair of periods in a bounded range of aspect ratios.
The estimates include coincident and adjacent sites.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic

open Real Filter Topology SpinTorus FK Spectral

variable {u γ ζ B K : ℝ} {f : Colour → ℝ}

theorem aspect : aspectCost Colour = 4 := by norm_num [aspectCost,penalty,q,Colour]

theorem point_decay (hg : 1 < γ) (hz : 4*π/15 < ζ) (hu : ζ + γ ≤ 2)
    (hK : 0 < K) (hB : 0 < B) :
    ∃ U : ℝ, 0 < U ∧ ∀ (f : Colour → ℝ) (N : ℕ), 0 < N →
      Sparse.Usable (meanSpin normalization f) γ K N →
      ∀ (n m : ℕ) [NeZero n] [NeZero m] (c : ℝ), 0 < c →
        c*N ≤ (↑(min n m):ℝ) → (↑(max n m):ℝ) ≤ B*N →
        ∀ (i : Fin m) (p : Fin n), |correlation normalization f i p| ≤
          U * exp (4*B/c) * ((N:ℝ)/(max (span i) (span p)+1:ℕ))^(ζ+γ) *
            meanSpin normalization f N := by
  obtain ⟨W,hw,h⟩ := power hz
  have hp : 0 < ζ := (by positivity : 0 < 4*π/15).trans hz
  have hk := lt_of_lt_of_le hK (le_max_left K (W*B^(ζ+γ)))
  refine ⟨_,mul_pos (pointCost_pos (ζ+γ))
    (mul_pos (mul_pos hw (rpow_pos_of_pos hB ζ)) hk),
    fun f N hN hR n m _ _ c hc low high i p => ?_⟩
  have ht := (h f).point calibrated hw hp.le (by linarith) hu hK hR hN hc hB low high i p
  rwa [aspect] at ht

theorem point_frequent (hf : ∑ i, f i = 0) (hv : spinVariance f = 1)
    (hu : 1+4*π/15 < u) (hu' : u < 2) (hB : 0 < B) :
    ∃ U : ℝ, 0 < U ∧ ∃ᶠ N : ℕ in atTop, Even N ∧
      ∀ (n m : ℕ) [NeZero n] [NeZero m] (c : ℝ), 0 < c →
        c*N ≤ (↑(min n m):ℝ) → (↑(max n m):ℝ) ≤ B*N →
        ∀ (i : Fin m) (p : Fin n), 0 ≤ correlation normalization f i p ∧
          correlation normalization f i p ≤
            U * exp (4*B/c) * ((N:ℝ)/(max (span i) (span p)+1:ℕ))^u *
              meanSpin normalization f N := by
  obtain ⟨γ,ζ,hg,hz,rfl⟩ := exponents hu
  obtain ⟨K,hK,hR⟩ := even_records hf hv hg
  obtain ⟨U,hU,h⟩ := point_decay hg hz hu'.le hK hB
  refine ⟨U,hU,(hR.and_eventually (eventually_gt_atTop 0)).mono ?_⟩
  rintro N ⟨⟨he,hr⟩,hN⟩
  exact ⟨he,fun n m _ _ c hc low high i p => ⟨correlation_nonneg calibrated hf i p,
    (le_abs_self _).trans (h f N hN hr n m c hc low high i p)⟩⟩

theorem point_unconditional :
    ∃ u U : ℝ, 1 < u ∧ u < 2 ∧ 0 < U ∧
      ∃ᶠ n : ℕ in atTop, Even n ∧ 0 < n ∧
        ∀ (i p : Fin n) [NeZero n],
          correlation normalization standard i p ≤
            U * ((n:ℝ)/(max (span i) (span p)+1:ℕ))^u *
              meanSpin normalization standard n := by
  obtain ⟨u,hu,hu'⟩ := exists_exponent
  obtain ⟨U,hU,h⟩ := point_frequent standard_centred standard_unit hu hu'
    (by norm_num : (0:ℝ) < 1)
  refine ⟨u,U * exp (4*1/1), by linarith [pi_pos],hu',by positivity,
    (h.and_eventually (eventually_gt_atTop 0)).mono ?_⟩
  rintro n ⟨⟨he,hn⟩,hp⟩
  exact ⟨he,hp,fun i p _ => (hn n n 1 one_pos (by simp) (by simp) i p).2⟩

end Quench.Potts.Three.Magnetic
