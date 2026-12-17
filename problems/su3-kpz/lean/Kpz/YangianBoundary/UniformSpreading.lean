import Kpz.YangianBoundary.UniformCompact

/-!
# Uniform transport for finite families of flows

For a compact set of nonzero Hamiltonians and finite temperatures,
one lower bound works for all three quantities of interest. These
are the curvature, the absolute velocity of the next flow divided
by inverse temperature, and the eventual linear spreading of the spin.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.RationalSquare

open Kpz.Setting Cells Periodic

variable {N d m n : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {c : Flows} (hc : width c + 1 ≤ m) (v : Fin N → ℝ) (β : ℝ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : E →ₗ[ℝ] Flows)

open Kpz.ThermalTransport

variable (hv : V.act v ≠ 0)
include hv

/-- Convergence of the conserved product on finite rings, uniform
even on compact sets containing the zero Hamiltonian. -/
theorem ring_curvature_compact {S : Set (E × ℝ)} (hs : IsCompact S)
    (hw : ∀ z, width (F z) + 1 ≤ m) :
    TendstoUniformlyOn (fun n (z : E × ℝ) =>
      let P := Q.countedRing (hw z.1) z.2 v n
      (gibbs P.H z.2 (P.Q * P.X * P.J)).re / (m*n : ℕ))
      (fun z => G.Cadj/2 * hess (Q.moment v) (z.2 • F z.1) (shift (F z.1)) (shift (F z.1)))
      atTop S := by
  obtain ⟨K,hK,hb⟩ := Q.compact_bounds v F hv hs hw
  have h := Q.ring_curvature_uniform (f:=fun z : S => F z.val.1)
    (b:=fun z => z.val.2) v (fun z => hw z.val.1) hv hK (fun z => (hb z.val z.property).1)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h ε hε] with n hn z hz
  exact hn ⟨z,hz⟩ (Set.mem_univ _)

/-- Uniform lower bounds in any finite family, including compact sets
that intersect the cancellation surface. -/
theorem spreading_uniform {S : Set (E × ℝ)} (hs : IsCompact S)
    (hne : ∀ z ∈ S, F z.1 ≠ 0) :
    ∃ k : ℝ, 0 < k ∧ ∃ T : ℝ, ∀ z ∈ S,
      k ≤ hess (Q.moment v) (z.2 • F z.1) (shift (F z.1)) (shift (F z.1)) ∧
      k * |z.2| ≤ |Q.drift v (shift (F z.1)) (z.2 • F z.1) / Q.susceptibility v (z.2 • F z.1)| ∧
      ∃ Y : Correlation,
        (∀ m : ℕ, width (F z.1) < m → ∀ t x,
          Tendsto (fun L : ℕ => (Q.siteRing (F z.1) (V.act v) (V.act v) z.2 t x (m*L)).re)
            atTop (𝓝 (Y.C t x))) ∧
        Y.χ = Q.susceptibility v (z.2 • F z.1) ∧
        ∀ t : ℝ, T ≤ t → k*t ≤ Y.moment 2 t := by
  obtain ⟨m,_,_,hw⟩ := finite_width F 0
  have hw' (z : E) : width (F z) + 1 ≤ m + 1 := Nat.succ_le_succ (hw z)
  obtain ⟨k,hk,T,hT⟩ := Q.compact_floor v F hv hs hw' hne
  refine ⟨k,hk,T,?_⟩
  intro z hz
  obtain ⟨ha,hb,ht⟩ := hT z hz
  refine ⟨ha,hb,(Q.physicalCharge (hw' z.1) v z.2 hv).correlation,?_,
    Q.physical_susceptibility (hw' z.1) v z.2 hv,ht⟩
  intro l hl t x
  let _ : NeZero l := ⟨by omega⟩
  rw [Q.cell_independent (hw' z.1) v z.2 hv (show width (F z.1) + 1 ≤ l from hl)]
  exact Q.spin_limit hl v z.2 hv t x

/-- The same bounds hold throughout a neighborhood of each point
where the evolution is nonzero. -/
theorem spreading_near {p : E × ℝ} (hp : F p.1 ≠ 0) :
    ∃ k : ℝ, 0 < k ∧ ∃ T : ℝ, ∀ᶠ z in 𝓝 p,
      k ≤ hess (Q.moment v) (z.2 • F z.1) (shift (F z.1)) (shift (F z.1)) ∧
      k * |z.2| ≤ |Q.drift v (shift (F z.1)) (z.2 • F z.1) / Q.susceptibility v (z.2 • F z.1)| ∧
      ∃ Y : Correlation,
        (∀ m : ℕ, width (F z.1) < m → ∀ t x,
          Tendsto (fun L : ℕ => (Q.siteRing (F z.1) (V.act v) (V.act v) z.2 t x (m*L)).re)
            atTop (𝓝 (Y.C t x))) ∧
        Y.χ = Q.susceptibility v (z.2 • F z.1) ∧
        ∀ t : ℝ, T ≤ t → k*t ≤ Y.moment 2 t := by
  obtain ⟨i,hi⟩ : ∃ i, F p.1 i ≠ 0 := by
    by_contra! h
    exact hp (by ext i; exact h i)
  let L : E →ₗ[ℝ] ℝ := (Finsupp.lapply i).comp F
  have hc : Continuous (fun w : E × ℝ => F w.1 i) :=
    L.continuous_of_finiteDimensional.comp continuous_fst
  have he : ∀ᶠ w in 𝓝 p, F w.1 ≠ 0 := by
    filter_upwards [(hc.tendsto p).eventually_ne hi] with w hw h
    exact hw (by rw [h]; rfl)
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp he
  let _ : ProperSpace (E × ℝ) := FiniteDimensional.proper ℝ (E × ℝ)
  obtain ⟨k,hk,T,hT⟩ := Q.spreading_uniform v F hv (isCompact_closedBall p r) (fun _ h => hs h)
  refine ⟨k,hk,T,?_⟩
  filter_upwards [Metric.closedBall_mem_nhds p hr] with z hz
  exact hT z hz

end Kpz.Yangian.RationalSquare
