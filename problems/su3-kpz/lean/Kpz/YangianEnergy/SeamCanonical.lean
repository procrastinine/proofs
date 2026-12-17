import Kpz.YangianEnergy.Canonical
import Kpz.YangianEnergy.SeamCovariance

/-!
# Uniform decay of the seam correction in the canonical covariance

The seam observable may couple the first and last sites of the ring,
and the test may occupy the whole interval between two buffers. The
cost is linear in the two operator norms and exponentially small in
the buffer width.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Yangian Kpz.ThermalState
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.Yangian.Periodic

open Seam

/-- The Gibbs state and the imaginary-time evolution may come from
different commuting Hamiltonians. This allows a magnetic field to vary
while keeping the evolved observable fixed. -/
theorem seam_strip (d : ℕ) [NeZero d] (K : ℝ) (hK : 0 ≤ K) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ {h w : Two d}, hᴴ = h → ‖h‖ ≤ K → ‖w‖ ≤ K →
      ∀ {n r : ℕ} (hL : 4 ≤ n+1) {X A : Obs d (n+1)},
        endsOnly 1 X → 2*r ≤ n+1 → 1 ≤ r →
        Before (n+1-r) A → After r A →
        Commute (hamiltonian hL h) (hamiltonian hL w) → ∀ t ∈ Set.Icc (0:ℝ) 1,
        ‖connected (hamiltonian hL h) 1 (imaginary (hamiltonian hL w) t X) A‖ ≤ C * ρ^r * ‖X‖ * ‖A‖ := by
  obtain ⟨B⟩ := buffer_exists (factor_one K 1 hK)
  obtain ⟨C,ρ,hc,hp,hr,he⟩ := approx_geometric d B
  have hf : 0 < factor K 1 := one_pos.trans_le B.one_le
  have hu := covarianceCost_pos K
  refine ⟨factor K 1 * C * covarianceCost K,ρ,by positivity,hp,hr,?_⟩
  intro h w hh hk hw n r hL X A hx hn hr' ha ha' hcomm t ht
  have hh' := hamiltonian_star hL hh
  let O := bondEnergy (openBond hh) (univ : Finset (Fin n))
  have ho : Oᴴ = O := bondEnergy_herm _ _
  have hz : ‖gibbs (hamiltonian hL h) 1 (weight (hamiltonian hL h) (-1) * weight O 1)‖ ≤
      factor K 1 := by
    refine (norm_gibbs_le _ _ _ hh').trans ?_
    unfold O
    rw [← open_sum hL hh]
    have hd := ratio _ _ (-1) hK (link_band hL h h)
      (unwrap_band hL h) (fun i => (link_norm hL h i).trans hk)
      (fun i => (unwrap_norm hL h i).trans hk) (fun i hi => (ite_eq_right hi).symm)
    rw [neg_neg, factor, abs_neg] at hd
    exact hd
  have hb : correctionBound (openBond hh) (1/2) ≤ factor K 1 :=
    (correctionBound_mono _ (by norm_num : |(1:ℝ)/2| ≤ |1|)).trans (factor_mono hh hk 1)
  have hi := adjusted_estimate hL hw hcomm hh hk (t := t) (by rw [abs_of_nonneg ht.1]; exact ht.2) hx
  have hv := he hb (by positivity) hi hn hr' ha ha'
  rw [adjustment_full hL hh] at hv
  rw [covariance_identity hh' ho, norm_mul]
  exact (mul_le_mul hz hv (norm_nonneg _) hf.le).trans_eq (by ring)

theorem seam_canonical (d : ℕ) [NeZero d] (K : ℝ) (hK : 0 ≤ K) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ {h : Two d}, hᴴ = h → ‖h‖ ≤ K →
      ∀ {n r : ℕ} (hL : 4 ≤ n+1) {X A : Obs d (n+1)},
        endsOnly 1 X → 2*r ≤ n+1 → 1 ≤ r →
        Before (n+1-r) A → After r A →
        ‖canonical (hamiltonian hL h) A X‖ ≤ C * ρ^r * ‖X‖ * ‖A‖ := by
  obtain ⟨C,ρ,hc,hp,hr,he⟩ := seam_strip d K hK
  refine ⟨C,ρ,hc,hp,hr,?_⟩
  intro h hh hk n r hL X A hx hn hr' ha ha'
  exact canonical_bound _ _ _ (he hh hk hk hL hx hn hr' ha ha' (Commute.refl _))

end Kpz.Yangian.Periodic
