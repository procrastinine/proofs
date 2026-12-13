module

public import Squeezing.GibbsContinuity
public import Squeezing.Polarized

@[expose] public section

/-!
# The thermal energy of a fully polarized product

A favorable cut gives a product with energy strictly below the parallel
product. A bound on the total negative exchange keeps the planar order
large at the crossing. The energy on the hot side is controlled with a
binomial tail estimate, so the inverse temperatures stay away from zero
uniformly in the number of spins.
-/

noncomputable section
namespace Squeezing.Polarized
open ChainOperators Exchange GuardHilbert Conjecture HybridGibbs HybridMatch GibbsSymmetry
open scoped InnerProductSpace

variable {N : ℕ} {Edge : Type*} [Fintype Edge]

def negativeMass (J : Edge → ℝ) : ℝ := ∑ e, max (-J e) 0

/-- The parallel state costs no exchange. A cut reversing k spins recovers
at least the exchange on the cut minus k in the units κ=1. -/
def favorable (l r : Edge → Fin N) (J : Edge → ℝ) : Prop :=
  ∃ k ≤ N, cut l r J (spins N k) + k ≤ -(N:ℝ)/64

theorem exchange_bounds (l r : Edge → Fin N) (J : Edge → ℝ)
    (v : Space N) (hv : ‖v‖=1) :
    -(2 * negativeMass J) ≤ expval (HybridQuench.exchange l r J) v ∧
    expval (HybridQuench.exchange l r J) v ≤ 2 * (∑ e, |J e|) := by
  rw [HybridQuench.exchange_form,negativeMass,Finset.mul_sum,Finset.mul_sum,
    ←Finset.sum_neg_distrib]
  have ht (e : Edge) :
      ‖v - permute (Equiv.swap (l e) (r e)) v‖^2 / 2 ≤ 2 := by
    have hh := norm_sub_le v (permute (Equiv.swap (l e) (r e)) v)
    rw [(permute _).norm_map,hv] at hh
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hh 2]
  constructor
  · apply Finset.sum_le_sum; intro e _
    have hw := mul_le_mul (le_max_left (-J e) 0) (ht e)
      (by positivity) (le_max_right _ _)
    linarith
  · apply Finset.sum_le_sum; intro e _
    have hw := mul_le_mul (le_abs_self (J e)) (ht e) (by positivity) (abs_nonneg _)
    linarith

theorem thermal_relation (l r : Edge → Fin N) (J : Edge → ℝ) (β : ℝ) :
    let H := magnet l r J 1
    gibbs H H β = gibbs H (HybridQuench.exchange l r J) β -
      gibbs H (planar N) β / N := by
  let H := magnet l r J 1
  change gibbs H (HybridQuench.exchange l r J + (((-1 / N : ℝ) : ℂ)) • planar N) β = _
  rw [gibbs_add,gibbs_smul]
  change _ = gibbs H _ _ - gibbs H _ _ / _
  ring

theorem exchange_floor (l r : Edge → Fin N) (J : Edge → ℝ)
    (hneg : negativeMass J ≤ N/32) (β : ℝ) :
    -(N:ℝ)/16 ≤ gibbs (magnet l r J 1) (HybridQuench.exchange l r J) β := by
  apply gibbs_lower_bound _ _ (hybrid_symm _ _ _ _)
  intro v hv
  linarith only [(exchange_bounds l r J v hv).1,hneg]

theorem order_at_energy (l r : Edge → Fin N) (J : Edge → ℝ)
    (hneg : negativeMass J ≤ N/32) {β : ℝ}
    (hE : gibbs (magnet l r J 1) (magnet l r J 1) β ≤ -((N:ℝ)+1)/4) :
    3*(N:ℝ)^2/16 ≤ gibbs (magnet l r J 1) (planar N) β := by
  by_cases hN : N=0
  · rw [thermal_relation] at hE
    simp only [hN,Nat.cast_zero,div_zero,sub_zero] at hE
    have hh := exchange_floor l r J hneg β
    simp only [hN,Nat.cast_zero] at hh
    linarith
  have hp : 0 < (N:ℝ) := by positivity
  rw [thermal_relation] at hE
  have he : 3*(N:ℝ)/16 ≤ gibbs (magnet l r J 1) (planar N) β / N := by
    linarith only [hE,exchange_floor l r J hneg β]
  linarith only [(le_div_iff₀ hp).1 he]

theorem spectral_width (hN : 0 < N) (l r : Edge → Fin N) (J : Edge → ℝ)
    {D : ℝ} (habs : (∑ e, |J e|) ≤ D*N)
    (v : Space N) (hv : ‖v‖=1) :
    -((2*D+1)*N) ≤ expval (magnet l r J 1) v ∧
      expval (magnet l r J 1) v ≤ (2*D+1)*N := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast hN
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hw : negativeMass J ≤ D*N :=
    le_trans (Finset.sum_le_sum fun e _ => max_le (neg_le_abs (J e)) (abs_nonneg _)) habs
  have hx : 0 ≤ expval (planar N) v := by
    change 0 ≤ (⟪v,jx N (jx N v) + transverse N 1 0 (transverse N 1 0 v)⟫_ℂ).re
    rw [inner_add_right,←jx_symmetric,←transverse_symmetric,Complex.add_re]
    exact add_nonneg (inner_self_nonneg (𝕜:=ℂ)) (inner_self_nonneg (𝕜:=ℂ))
  have hs : expval (planar N) v / N ≤ N := by
    apply (div_le_iff₀ hp).2
    change expval ((jx N)^2 + (transverse N 1 0)^2) v ≤ _
    nlinarith [HybridCap.planar_upper v hv]
  have he := exchange_bounds l r J v hv
  rw [magnet,hybrid_form,div_mul_eq_mul_div,one_mul]
  constructor
  · linarith only [he.1,hw,hs]
  · linarith only [he.2,habs,div_nonneg hx hp.le,hp]


def hot (D : ℝ) : ℝ := 1/(64*(2*D+1))

theorem hot_positive {D : ℝ} (hD : 0 ≤ D) : 0 < hot D := by
  unfold hot; positivity

theorem above (hN : 64 ≤ N) (l r : Edge → Fin N) (J : Edge → ℝ)
    {D : ℝ} (hD : 0 ≤ D) (habs : (∑ e, |J e|) ≤ D*N)
    (hneg : negativeMass J ≤ N/32) {β : ℝ} (hβ : 0 ≤ β) (ht : β ≤ hot D) :
    -(N:ℝ)/4 ≤ gibbs (magnet l r J 1) (magnet l r J 1) β := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hw : β*((2*D+1)*N - -((2*D+1)*N)) ≤ N/32 := calc
    _ ≤ hot D*((2*D+1)*N - -((2*D+1)*N)) :=
      mul_le_mul_of_nonneg_right ht (by rw [sub_neg_eq_add]; positivity)
    _ = _ := by rw [hot,sub_neg_eq_add,←two_mul]; field_simp; norm_num
  have hu := hot_planar hN _ (hybrid_symm l r J 1)
    (HybridCasimir.charge_invariant l r J 1) hβ hw
    (spectral_width (by omega) l r J habs)
  have hd : gibbs (magnet l r J 1) (planar N) β / N ≤ 3*N/16 := by
    apply (div_le_iff₀ hp).2
    change gibbs (magnet l r J 1) (planar N) β ≤ _ at hu
    linarith only [hu]
  rw [thermal_relation]
  linarith only [hd,exchange_floor l r J hneg β]

theorem cut_trial (hN : 0<N) (l r : Edge → Fin N) (J : Edge → ℝ)
    (hcut : favorable l r J) :
    ∃ v : Space N, ‖v‖=1 ∧
      expval (magnet l r J 1) v ≤ -((N:ℝ)+1)/4 - N/64 := by
  obtain ⟨k,hk,h⟩ := hcut
  refine ⟨HybridProduct.ket (spins N k), HybridProduct.ket_norm _, ?_⟩
  rw [magnet,HybridProduct.energy_eq hN,prefix_energy hN hk]
  have hp : 0 < (N:ℝ) := by exact_mod_cast hN
  have hs : (N:ℝ) - 4*k ≤ ((N:ℝ)-2*k)^2/N := by
    rw [le_div_iff₀ hp]; nlinarith [sq_nonneg (k:ℝ)]
  linarith only [h,hs]

theorem below (hN : 0<N) (l r : Edge → Fin N) (J : Edge → ℝ)
    (hcut : favorable l r J) {β : ℝ} (hβ : 64 ≤ β) :
    gibbs (magnet l r J 1) (magnet l r J 1) β ≤ -((N:ℝ)+1)/4 := by
  have hp : 0 < β := by linarith
  have he : N*Real.log 2/β ≤ (N:ℝ)/64 := by
    have hl : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    rw [div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) N),
      mul_le_mul_of_nonneg_left hβ (Nat.cast_nonneg (α:=ℝ) N)]
  obtain ⟨v,hv,ht⟩ := cut_trial hN l r J hcut
  apply (energy_entropy _ (hybrid_symm l r J 1) _ hp v hv).trans
  unfold magnet at ht
  linarith only [ht,he]

/-- The Gibbs mean of this very Hamiltonian equals the parallel product
energy at a positive inverse temperature in a compact size-independent
interval. No estimate on the density of states is assumed. -/
theorem thermal_match (hN : 64 ≤ N) (l r : Edge → Fin N) (J : Edge → ℝ)
    {D : ℝ} (hD : 0 ≤ D) (habs : (∑ e, |J e|) ≤ D*N)
    (hneg : negativeMass J ≤ N/32) (hcut : favorable l r J) :
    let H := magnet l r J 1
    ∃ β ∈ Set.Icc (hot D) 64, gibbs H H β = expval H (plusX N) ∧
      3*(N:ℝ)^2/16 ≤ gibbs H (planar N) β := by
  let H := magnet l r J 1
  have hn : 0<N := by omega
  have heq : expval H (plusX N) = -((N:ℝ)+1)/4 := by
    simp only [H,energy hn,neg_one_mul]
  have hd : hot D ≤ 64 := by
    rw [hot,div_le_iff₀ (by positivity : 0 < 64*(2*D+1))]
    linarith
  have hcc : -((N:ℝ)+1)/4 ∈ Set.Icc (gibbs H H 64) (gibbs H H (hot D)) :=
    ⟨below hn l r J hcut le_rfl,le_trans (by linarith)
      (above hN l r J hD habs hneg (hot_positive hD).le le_rfl)⟩
  obtain ⟨β,hβ,hE⟩ := intermediate_value_Icc' hd
    (GibbsContinuity.energy H (hybrid_symm _ _ _ _)).continuousOn hcc
  exact ⟨β,hβ,hE.trans heq.symm,order_at_energy l r J hneg hE.le⟩

end Squeezing.Polarized
