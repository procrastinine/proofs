module

public import Squeezing.Axial
public import Squeezing.ChargeTorque

@[expose] public section

/-!
# Resolving the easy plane in a growing family

For a rotationally invariant K with an added nonnegative energy a Q², two
distinct conditions determine easy-plane order. Total spin must remain
macroscopic, and the anisotropy across an extensive range of charges must
diverge. The second statement has a dynamical interpretation in terms of
the available preparation time.
-/

noncomputable section
namespace Squeezing
open ChainOperators Conjecture HybridCasimir HybridGibbs ChargeTorque Filter
open scoped Topology

/-- A microscopic decomposition of the Hamiltonian on each finite volume. -/
structure Quadratic (f : Family) where
  K : (k : ℕ) → Op (f.sites k)
  a : ℕ → ℝ
  invariant : ∀ k, Rotational (K k)
  nonneg : ∀ k, 0 ≤ a k
  hamiltonian : ∀ k, f.H k = system (K k) (a k)

/-- Order of the total spin, with no preference for any plane built in. -/
def macroscopic (f : Family) (β : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop,
    c * (f.sites k : ℝ)^2 ≤ gibbs (f.H k) (casimir (f.sites k)) β

namespace Quadratic
variable {f : Family} {β : ℝ}

theorem conserved (d : Quadratic f) : chargeInvariant f := by
  intro k
  rw [d.hamiltonian]
  exact charge (d.invariant k) _

theorem size_square (f : Family) :
    Tendsto (fun k => (f.sites k : ℝ)^2) atTop atTop :=
  (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    (tendsto_natCast_atTop_atTop.comp f.growing)

theorem axial_limit (d : Quadratic f) (hβ : 0 < β)
    (hs : Tendsto (fun k => d.a k * (f.sites k:ℝ)^2) atTop atTop) :
    Tendsto (fun k => gibbs (f.H k) ((jz (f.sites k))^2) β /
      (f.sites k:ℝ)^2) atTop (𝓝 0) := by
  have ht := (tendsto_inv_atTop_zero.comp hs).const_mul (1/(2*β))
  have hu := (tendsto_inv_atTop_zero.comp (size_square f)).const_mul (1/4)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (h:=fun k => 1/(2*β)*(d.a k * (f.sites k:ℝ)^2)⁻¹ + 1/4*((f.sites k:ℝ)^2)⁻¹)
    tendsto_const_nhds (by simpa only [Function.comp_def,mul_zero,add_zero] using! (ht.add hu))
  · exact Eventually.of_forall fun k =>
      div_nonneg (axial_nonneg _ (f.hermitian k) _) (sq_nonneg _)
  · filter_upwards [hs.eventually (eventually_gt_atTop 0)] with k hk
    have ha : 0 < d.a k := pos_of_mul_pos_left hk (sq_nonneg _)
    have hi := d.invariant k
    rw [d.hamiltonian]
    apply (div_le_div_of_nonneg_right
      (Axial.gibbs_bound_isotropic _ hi.symmetric hi.x hi.y hi.z _ _ ha hβ)
      (sq_nonneg (f.sites k : ℝ))).trans
    apply le_of_eq
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring

theorem total_of_order (h : ordered f β) : macroscopic f β := by
  obtain ⟨c,hc,hp⟩ := h.1
  refine ⟨c,hc,?_⟩
  filter_upwards [hp] with k hk
  rw [casimir,GibbsSymmetry.gibbs_add]
  exact hk.trans (le_add_of_nonneg_right (axial_nonneg _ (f.hermitian k) _))

theorem order_of_limit (hm : macroscopic f β)
    (hz : Tendsto (fun k => gibbs (f.H k) ((jz (f.sites k))^2) β /
      (f.sites k:ℝ)^2) atTop (𝓝 0)) : ordered f β := by
  obtain ⟨c,hc,h⟩ := hm
  have hhalf : 0 < c/2 := by positivity
  refine ⟨⟨c/2,hhalf,?_⟩,hz⟩
  filter_upwards [h,hz.eventually_lt_const hhalf,(size_square f).eventually
    (eventually_gt_atTop 0)] with k hk hq hp
  rw [casimir,GibbsSymmetry.gibbs_add] at hk
  unfold jy
  linarith only [hk,(div_lt_iff₀ hp).mp hq]

/-- Necessity in the thermal criterion. The proof also treats arbitrarily
many volumes on which the anisotropy vanishes exactly. -/
theorem resolved (d : Quadratic f) (hβ : 0 < β) (h : ordered f β) :
    Tendsto (fun k => d.a k * (f.sites k:ℝ)^2) atTop atTop := by
  obtain ⟨⟨c,hc,hp⟩,hz⟩ := h
  apply tendsto_atTop.2
  intro b
  let B := max b 1
  have hb : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have he : 0 < c / (4*(1+2*β*B)) := by positivity
  filter_upwards [hp,hz.eventually_lt_const he,
    (size_square f).eventually (eventually_gt_atTop (4*β*B))] with k ho hq hn
  by_contra! ha
  have hr : d.a k * (f.sites k:ℝ)^2 ≤ B := ha.le.trans (le_max_left _ _)
  have hn' : 0 < (f.sites k:ℝ)^2 := lt_trans (by positivity) hn
  have ht : β*d.a k ≤ 1/4 := by
    apply (mul_le_mul_iff_of_pos_right hn').mp
    linarith only [hn,mul_le_mul_of_nonneg_left hr hβ.le]
  have hl :
      gibbs (f.H k) (planar (f.sites k)) β ≤
        4*(1+2*β*d.a k*(f.sites k:ℝ)^2)*gibbs (f.H k) ((jz (f.sites k))^2) β := by
    rw [d.hamiltonian]
    exact axial_lower_small (d.invariant k) (d.nonneg k) hβ.le ht
  have h0 := axial_nonneg (f.H k) (f.hermitian k) β
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hr hβ.le) h0
  have hq' := (lt_div_iff₀ (by positivity : 0 < 4*(1+2*β*B))).mp hq
  rw [div_mul_eq_mul_div,div_lt_iff₀ hn'] at hq'
  change c*(f.sites k:ℝ)^2 ≤ gibbs (f.H k) (planar _) β at ho
  linarith only [ho,hq',hl,hh]

theorem order_iff (d : Quadratic f) (hβ : 0 < β) :
    ordered f β ↔ macroscopic f β ∧
      Tendsto (fun k => d.a k * (f.sites k:ℝ)^2) atTop atTop :=
  ⟨fun h => ⟨total_of_order h,d.resolved hβ h⟩,
   fun h => order_of_limit h.1 (d.axial_limit hβ h.2)⟩

end Quadratic
end Squeezing
