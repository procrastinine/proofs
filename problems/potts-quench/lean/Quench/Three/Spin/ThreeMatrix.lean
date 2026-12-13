module

public import Quench.Three.Spin.ThreePoint
public import Quench.Potts.Marks.Outgoing

/-!
# Quantum spin matrix elements at the three-state critical point

A single normalization controls every comparable circumference and
both energy cutoffs. The extra restriction to a fixed momentum
difference saves one power of the outgoing energy. Neither the
matrix bounds nor the time-window comparison use a continuum field.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic

open Real Filter Topology SpinTorus FK Spectral RowSpectrum

variable {γ ζ u r B R : ℝ} {f : Colour → ℝ}

theorem matrix_bound (hg : 1 < γ) (hz : 4*π/15 < ζ) (hu : ζ+γ ≤ 2)
    (hR : 0 < R) (hr : 0 < r) (hB : 0 < B) :
    ∃ T : ℝ, 0 < T ∧ ∀ (f : Colour → ℝ), (∑ i, f i) = 0 → spinVariance f = 1 →
      ∀ N : ℕ, 0 < N → Sparse.Usable (meanSpin normalization f) γ R N →
      ∀ (n : ℕ) [NeZero n], r*N ≤ n → (n:ℝ) ≤ B*N →
      ∀ S : RowSpectrum Colour n, S.Orthonormal →
      ∀ K H δ : ℝ, 1 ≤ K → 1 ≤ H → 0 < δ → δ ≤ 1 →
        S.MatrixBound f ell K H (ζ+γ)
          (T * exp (T/δ + δ*K) * meanSpin normalization f N) := by
  obtain ⟨W,_,hw,_,h⟩ := bounds
  obtain ⟨U,hU,hp⟩ := point_decay hg hz hu hR (show 0 < 2*B by positivity)
  have h₁ : 1 < ζ+γ := by linarith [pi_pos]
  obtain ⟨T,hT,ht⟩ := window_bound (B := B) calibrated bounded_heat hw hr h₁ hu hU (4*(2*B))
  refine ⟨T,hT,fun f hf hv N hN hA n _ hl he =>
    ht f hv N n _ hN hl he (h f hf hv N hN).1 ?_⟩
  exact fun m _ => hp f N hN hA n m

theorem matrix_frequent (hf : ∑ i, f i = 0) (hv : spinVariance f = 1)
    (hu : 1+4*π/15 < u) (hu' : u < 2) (hr : 0 < r) (hB : 0 < B) :
    ∃ T : ℝ, 0 < T ∧ ∃ᶠ N : ℕ in atTop, Even N ∧
      ∀ (n : ℕ) [NeZero n], r*N ≤ n → (n:ℝ) ≤ B*N →
      ∀ S : RowSpectrum Colour n, S.Orthonormal →
      ∀ K H δ : ℝ, 1 ≤ K → 1 ≤ H → 0 < δ → δ ≤ 1 →
        S.MatrixBound f ell K H u
          (T * exp (T/δ + δ*K) * meanSpin normalization f N) := by
  obtain ⟨γ,ζ,hg,hz,rfl⟩ := exponents hu
  obtain ⟨R,hR,hR'⟩ := even_records hf hv hg
  obtain ⟨T,hT,h⟩ := matrix_bound hg hz hu'.le hR hr hB
  exact ⟨T,hT,(hR'.and_eventually (eventually_gt_atTop 0)).mono fun N hN =>
    ⟨hN.1.1,h f hf hv N hN.2 hN.1.2⟩⟩

theorem matrix_unconditional :
    ∃ u T : ℝ, 1 < u ∧ u < 2 ∧ 0 < T ∧
      ∃ᶠ n : ℕ in atTop, Even n ∧ 0 < n ∧
        ∀ (S : RowSpectrum Colour n) [NeZero n], S.Orthonormal →
        ∀ K H δ : ℝ, 1 ≤ K → 1 ≤ H → 0 < δ → δ ≤ 1 →
          S.MatrixBound standard ell K H u
            (T * exp (T/δ + δ*K) * meanSpin normalization standard n) := by
  obtain ⟨u,hu,hu'⟩ := exists_exponent
  obtain ⟨T,hT,h⟩ := matrix_frequent standard_centred standard_unit hu hu'
    (by norm_num : (0:ℝ) < 1) (by norm_num : (0:ℝ) < 1)
  refine ⟨u,T, by linarith [pi_pos],hu',hT,
    (h.and_eventually (eventually_gt_atTop 0)).mono ?_⟩
  rintro n ⟨⟨he,hn⟩,hp⟩
  exact ⟨he,hp,fun S _ => hn n (by simp) (by simp) S⟩

end Quench.Potts.Three.Magnetic
