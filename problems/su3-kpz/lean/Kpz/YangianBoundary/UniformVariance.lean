import Kpz.YangianBoundary.UniformBounds

/-!
# A common fourth-moment estimate for the conserved projections

The tilted variance compares to a free interval even when the
tilting observable varies. The loss at the seam only involves the
upper bound on the local energy, and the free variance is quadratic
in the local norm of the tilting observable.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Periodic

open Kpz.Setting

variable {ι : Type*} {d m : ℕ} [NeZero d] [NeZero m] {K : ℝ}

open Kpz.ThermalTransport

theorem uniform_tilt (d : ℕ) [NeZero d] (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℕ} [NeZero L] (hL : 4 ≤ L)
      {h W : Two d}, hᴴ = h → Wᴴ = W → ‖h‖ ≤ K → ‖W‖ ≤ K →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι ≃ Cfg d L) {H X : Mat ι},
      reindex e e H = hamiltonian hL h → reindex e e X = hamiltonian hL W →
      ∀ {β s : ℝ}, |β| ≤ K → |s| ≤ 1 →
      |(connected (tilt H β X s) 1 X X).re| ≤ C * L := by
  let U := K*K + K
  have hu : 0 ≤ U := by unfold U; positivity
  obtain ⟨B⟩ := buffer_exists (factor_one U (1/2) hu)
  refine ⟨Seam.factor U (1/2)^4 * linearCost B K,
    mul_nonneg (by positivity) (linearCost_nonneg B _ hK),?_⟩
  intro L _ hL h W hh hw h₁ h₂ ι _ _ e H X hH hX β s hb hs
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
  rw [← tilt_change e,hH,hX,tilt_hamiltonian,mul_assoc]
  have ht := tilt_herm hh hw β s
  have hk : ‖tilt h β W s‖ ≤ U := by
    refine (tilt_norm h W hb hs).trans ?_
    rw [abs_of_nonneg hK]
    exact add_le_add (mul_le_mul_of_nonneg_left h₁ hK) h₂
  refine (variance_comparison hL ht hk _ (hamiltonian_star hL hw)).trans
    (mul_le_mul_of_nonneg_left ((open_variance hL (openBond ht) B (factor_mono ht hk _) hw).trans
      (mul_le_mul_of_nonneg_right ?_ (by positivity))) (by positivity))
  have := B.qpos
  have := B.coeff_pos
  have := geomMass_nonneg B.rho_pos.le
  unfold linearCost
  gcongr

end Kpz.Yangian.Periodic

namespace Kpz.Yangian.RationalSquare

open Kpz.Setting Cells Periodic

variable {N d m n : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {c : Flows} (hc : width c + 1 ≤ m) (v : Fin N → ℝ) (β : ℝ)

variable {K : ℝ}

theorem smallFields_uniform (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {c : Flows} (hc : width c + 1 ≤ m) {β : ℝ},
      Q.CellBounds hc v β K → ∀ {L : ℕ} [NeZero L], 4 ≤ L →
        (Q.countedRing hc β v L).SmallFields β (m*L : ℕ) C := by
  obtain ⟨C,hc₀,he⟩ := uniform_tilt (d^m) hK
  refine ⟨C,hc₀,?_⟩
  intro c hc β hb L _ hL
  rw [Q.countedRing_eq]
  obtain ⟨hq,hx,_⟩ := Q.flow_means (fit (L:=L) hc) β v
  apply (ThermalHierarchy.Ring.smallFields_of_zero _ hq hx _ _).mpr
  intro Z hZ s hs
  have hl : (L:ℝ) ≤ (m*L : ℕ) := by exact_mod_cast Nat.le_mul_of_pos_left L (NeZero.pos m)
  have hl' : 1 ≤ ((m*L : ℕ) : ℝ) := by exact_mod_cast NeZero.pos (m*L)
  have hs' := (abs_le.mpr hs).trans (inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hl'))
  let e := pack d m L
  let H := Q.localTerm (Nat.le_of_succ_le hc)
  let W := Q.localTerm ((width_shift c).trans hc)
  let Y := spinTerm (V.act v) (V.act_herm v) m
  apply le_trans _ (mul_le_mul_of_nonneg_left hl hc₀)
  rcases hZ with rfl|hZ
  · exact he hL H.bond_herm Y.bond_herm hb.energy hb.spin e
      (Q.flow_grouped _ hL) (Y.grouped hL) hb.temp hs'
  rw [Set.mem_singleton_iff.mp hZ]
  change |(connected (tilt (Q.flow (m*L) c) β (ThermalState.centered _ _ (Q.flow _ (shift c))) s)
    1 (ThermalState.centered _ _ (Q.flow _ (shift c))) (ThermalState.centered _ _ (Q.flow _ (shift c)))).re| ≤ _
  erw [tilt_center (Q.flow (m*L) c) (Q.flow (m*L) (shift c)) β
    (Q.flow_herm c) (Q.flow_herm (shift c)) s]
  exact he hL H.bond_herm W.bond_herm hb.energy hb.next e
    (Q.flow_grouped _ hL) (Q.flow_grouped _ hL) hb.temp hs'

end Kpz.Yangian.RationalSquare
