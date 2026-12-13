module

public import Squeezing.QuarticThermalSplitDistance

@[expose] public section

/-!
# Energy matching after the symmetric-sector shift

The shift makes the polarized energies equal exactly. Both Hamiltonians
still have energy crossings in the same compact interval of inverse
temperatures, and both have planar order there.
-/

noncomputable section
namespace Squeezing.QuarticThermal

open ChainOperators ChainProjection HybridCasimir HybridQuench HybridGibbs Conjecture
open Axial GuardHilbert
open scoped InnerProductSpace

variable {N : ℕ} {Edge : Type*} [Fintype Edge] {l r : Edge → Fin N} {J : Edge → ℝ}

theorem projector_form (v : Space N) (hv : ‖v‖=1) :
    expval (projector N) v ∈ Set.Icc (0:ℝ) 1 := by
  have he : expval (projector N) v = ‖projector N v‖^2 := by
    rw [expval,←projector_idempotent,←projector_hermitian,projector_idempotent]
    exact (@norm_sq_eq_re_inner ℂ _ _ _ _ (projector N v)).symm
  have h : expval (projector N) v ≤ ‖projector N v‖ := by
    apply (Complex.re_le_norm _).trans
    simpa only [hv,one_mul] using norm_inner_le_norm v (projector N v)
  rw [he] at h ⊢
  exact ⟨sq_nonneg _,by nlinarith⟩

theorem split_energy (l r : Edge → Fin N) (J : Edge → ℝ) :
    expval (split l r J) (plusX N) = expval (magnet l r J 0) (plusX N) := by
  have h := congrArg (fun A : Op N => A (plusX N)) (split_projector l r J)
  simp only [mul_apply_eq_comp,projector_fixes _ (plusX_symmetric _)] at h
  rw [expval,expval,h]

theorem polarized_gap (hN : 0 < N) (l r : Edge → Fin N) (J : Edge → ℝ) :
    expval (magnet l r J 1) (plusX N) = expval (magnet l r J 0) (plusX N) + 1/4 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hf : potential N 1 = (fun m => potential N 0 m + (1/(N:ℝ))*m^2) := by
    funext m
    unfold potential
    ring
  have he : expval (profile N (fun m => (1/(N:ℝ))*m^2)) (plusX N) = 1/4 := by
    rw [←Polarized.plus_product,ket_profile,←Finset.mul_sum,mul_div_assoc,BinomialMoment.second]
    field_simp
  rw [magnet,magnet,hf,profile_add,←add_assoc,form_add,he]

theorem shifted_energy (hN : 0 < N) (l r : Edge → Fin N) (J : Edge → ℝ) :
    expval (shifted l r J) (plusX N) = expval (magnet l r J 1) (plusX N) := by
  have he : expval (projector N) (plusX N) = 1 := by
    simp [expval,projector_fixes _ (plusX_symmetric _),inner_self_eq_norm_sq_to_K,plusX_norm]
  rw [shifted,form_add,split_energy,CollectiveTraces.expval_rsmul,he,mul_one,
    polarized_gap hN]

theorem shifted_delta (l r : Edge → Fin N) (J : Edge → ℝ) (v : Space N) (hv : ‖v‖=1) :
    expval (split l r J) v ≤ expval (shifted l r J) v ∧
      expval (shifted l r J) v ≤ expval (split l r J) v + 1/4 := by
  rw [shifted,form_add,CollectiveTraces.expval_rsmul]
  exact ⟨by linarith only [(projector_form v hv).1],by linarith only [(projector_form v hv).2]⟩

theorem shifted_plane (l r : Edge → Fin N) (J : Edge → ℝ)
    (β : ℝ) (hβ : 0 ≤ β) :
    2*gibbs (shifted l r J) ((jz N)^2) β ≤ gibbs (shifted l r J) (planar N) β := by
  let K := base l r J + ((1/4:ℝ):ℂ) • projector N
  have hK : Rotational K := (base_rotational _ _ _).add ((rotational_projector N).scalar _)
  have hc : Commute K (1 - projector N) := (Commute.one_right _).sub_right
    ((projector_base l r J).symm.add_left (commute_scalar (Commute.refl _) _))
  obtain ⟨s⟩ := levels hK (rotational_complement N) hc
  have he : shifted l r J = curved K (1 - projector N) := by
    rw [shifted,split_curved]
    unfold curved K
    abel
  rw [he]
  exact s.plane_bound (fun i => (s.split_interval i).1) β hβ

theorem split_bounds (hN : 0 < N) {D : ℝ} (habs : (∑ e, |J e|) ≤ D*N)
    (hneg : Polarized.negativeMass J ≤ N/32) (l r : Edge → Fin N) :
    Bounds (split l r J) D := by
  obtain ⟨s⟩ := split_levels l r J
  rw [split_curved]
  exact curved_bounds hN _ _ _ habs hneg (rotational_complement _) s s.split_interval

theorem reference_width (hN : 0 < N) {D : ℝ} (habs : (∑ e, |J e|) ≤ D*N)
    (l r : Edge → Fin N) (v : Space N) (hv : ‖v‖ = 1) :
    expval (magnet l r J 1) v + 1/4 ≤ (2*D+1)*N := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hf : expval (profile N (potential N 1)) v ≤ 5*(N:ℝ)/16 := by
    apply le_trans _ (profile_const _ v hv).le
    apply profile_compare
    intro m hcap
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) hcap 2
    rw [sq_abs] at h₂
    have hr := residual_upper hN (le_refl 1) m hcap
    unfold residual at hr
    have ht : (1/(4*(N:ℝ)))*m^2 + 1/N*m^2 ≤ 5*(N:ℝ)/16 := by
      field_simp
      linarith only [h₂]
    linarith only [hr,ht]
  rw [magnet,form_add,base,form_add,CollectiveTraces.expval_rsmul,
    div_mul_eq_mul_div,neg_one_mul,neg_div]
  have hc := div_nonneg (casimir_nonneg v) hn.le
  linarith only [habs,(Polarized.exchange_bounds l r J v hv).2,hf,hn',hc]

theorem shifted_bounds (hN : 0 < N) {D : ℝ} (habs : (∑ e, |J e|) ≤ D*N)
    (hneg : Polarized.negativeMass J ≤ N/32) (l r : Edge → Fin N) :
    Bounds (shifted l r J) D := by
  refine ⟨shifted_symmetric _ _ _,shifted_conserved _ _ _,?_,shifted_plane l r J⟩
  intro v hv
  have h := shifted_delta l r J v hv
  refine ⟨((split_bounds hN habs hneg l r).width v hv).1.trans h.1,?_⟩
  obtain ⟨s⟩ := split_levels l r J
  have hm : expval (split l r J) v ≤ expval (magnet l r J 1) v := by
    rw [split_curved]
    exact (s.sandwich s.split_interval v).2
  exact h.2.trans ((add_le_add_left hm (1/4)).trans (reference_width hN habs l r v hv))

theorem split_match_order (hN : 256 ≤ N) {D : ℝ} (hD : 0 ≤ D) (habs : (∑ e, |J e|) ≤ D*N)
    (hneg : Polarized.negativeMass J ≤ N/32) (hcut : Polarized.favorable l r J) :
    let H := split l r J
    ∃ β ∈ Set.Icc (Polarized.hot D) 64, gibbs H H β = expval H (plusX N) ∧
      (N:ℝ)^2/8 ≤ gibbs H (planar N) β := by
  obtain ⟨s⟩ := split_levels l r J
  rw [split_curved]
  exact curved_match hN _ _ _ hD habs hneg hcut (rotational_complement _) s s.split_interval

theorem aligned_order {H : Op N} (hN : 256 ≤ N) {D : ℝ} (hD : 0 ≤ D)
    (hcut : Polarized.favorable l r J) (hw : Bounds H D)
    (he : expval H (plusX N) = expval (magnet l r J 1) (plusX N))
    (ht : ∀ v, ‖v‖=1 → expval H v ≤ expval (magnet l r J 1) v + 1/4) :
    ∃ β ∈ Set.Icc (Polarized.hot D) 64, gibbs H H β = expval H (plusX N) ∧
      (N:ℝ)^2/8 ≤ gibbs H (planar N) β := by
  have hn : 0 < N := by omega
  apply hw.crossing hN hD (he.trans_le (energy hn _ _ _ (le_refl 1)))
  obtain ⟨v,hv,hc⟩ := cut_trial hn l r J hcut 1
  apply (energy_entropy _ hw.symm 64 (by norm_num) v hv).trans
  have hs : (256:ℝ) ≤ N := by exact_mod_cast hN
  linarith only [hc,hs,he,ht v hv,
    mul_le_mul_of_nonneg_left log_two_bound (Nat.cast_nonneg N)]

theorem shifted_match_order (hN : 256 ≤ N) {D : ℝ} (hD : 0 ≤ D) (habs : (∑ e, |J e|) ≤ D*N)
    (hneg : Polarized.negativeMass J ≤ N/32) (hcut : Polarized.favorable l r J) :
    let H := shifted l r J
    ∃ β ∈ Set.Icc (Polarized.hot D) 64, gibbs H H β = expval H (plusX N) ∧
      (N:ℝ)^2/8 ≤ gibbs H (planar N) β := by
  have hn : 0 < N := by omega
  have hw := shifted_bounds hn habs hneg l r
  apply aligned_order hN hD hcut hw (shifted_energy hn _ _ _)
  intro v hv
  apply (shifted_delta l r J v hv).2.trans
  obtain ⟨s⟩ := split_levels l r J
  rw [split_curved]
  exact add_le_add_left (s.sandwich s.split_interval v).2 _

end Squeezing.QuarticThermal
