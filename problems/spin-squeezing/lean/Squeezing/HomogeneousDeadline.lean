module

public import Squeezing.HomogeneousReadout
public import Squeezing.HomogeneousUniform

@[expose] public section

/-!
# From a finite spectral gap test to a deadline for squeezing

An operator-norm error $N^{-4}$ suffices for the sharp spin asymptotic.
The finite-time statement needs a separation bound only for the
integer combinations that would spoil the target twist.
-/

noncomputable section
namespace Squeezing.Homogeneous

open ChainOperators Conjecture Mixed MixedNoise GraphCost GuardHilbert Filter Stability
open scoped Topology

variable {N : ℕ} {H : Op N} {ψ φ : Space N} {δ t χ w T : ℝ}

def tolerance (N : ℕ) := 1/(N:ℝ)^4

theorem polarized_pair (hN : 0 < (N:ℝ)) (h : ‖ψ‖ = 1) (k : ‖φ‖ = 1)
    (hd : ‖ψ-φ‖ ≤ δ) (he : δ ≤ 1/72)
    (hx : 3/4 ≤ magnetization (Mixed.projector φ)) :
    Bright ψ ∧ Bright φ ∧
      |magnetization (Mixed.projector ψ)-magnetization (Mixed.projector φ)| ≤ 2*δ := by
  rw [magnetization,moment,div_mul_eq_mul_div,le_div_iff₀ hN] at hx
  have hu := change h k hd (jx_norm N)
  have hb := mul_le_mul_of_nonneg_right he hN.le
  refine ⟨⟨hN,h,?_⟩,⟨hN,k,?_⟩,?_⟩
  · linarith only [hx,hb,(abs_le.mp hu).1,hN]
  · linarith only [hx,hN]
  rw [magnetization,magnetization,moment,moment,←mul_sub,abs_mul,abs_of_pos (by positivity)]
  exact (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2/(N:ℝ))).trans_eq (by field_simp)

theorem pair_vectors (hH : H.toLinearMap.IsSymmetric)
    (hh : ‖propagator H t - phase w • twist N χ‖ < δ) :
    ∃ ψ φ : Space N, ‖ψ‖ = 1 ∧ ‖φ‖ = 1 ∧ ‖ψ-φ‖ ≤ δ ∧
      Mixed.projector ψ = quench H t ∧ Mixed.projector φ = state N 1 χ := by
  have hz : (jz N^2).toLinearMap.IsSymmetric := by
    have hs : star (jz N) = jz N :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (axial_symmetric N)
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    change star (jz N^2) = _
    rw [star_pow,hs]
  refine ⟨propagator H t (plusX N),phase w • twist N χ (plusX N),?_,?_,?_,rfl,?_⟩
  · rw [ContinuousLinearMap.norm_map_of_mem_unitary (propagator_unitary hH t),plusX_norm]
  · rw [norm_smul,phase_norm,one_mul,twist,
      ContinuousLinearMap.norm_map_of_mem_unitary (propagator_unitary hz χ),plusX_norm]
  · have hu := (propagator H t - phase w • twist N χ).le_opNorm (plusX N)
    rw [sub_apply,smul_apply,plusX_norm,mul_one] at hu
    exact hu.trans hh.le
  rw [phase_projector _ _ (phase_norm w),←evolve_projector,initial,twist_product]

theorem tolerance_bound (hN : 224 ≤ (N:ℝ)) :
    tolerance N ≤ 1/72 ∧ (N:ℝ)*(50000*tolerance N) ≤ 1/(N:ℝ) ∧
      2*tolerance N ≤ 1/(N:ℝ) := by
  have hp : 0 < (N:ℝ) := by linarith only [hN]
  unfold tolerance
  refine ⟨?_,?_,?_⟩
  · exact one_div_le_one_div_of_le (by norm_num) ((by norm_num : (72:ℝ) ≤ 224^4).trans
      (pow_le_pow_left₀ (by norm_num) hN 4))
  · field_simp
    nlinarith only [hN]
  field_simp
  exact (by norm_num : (2:ℝ) ≤ 224^3).trans (pow_le_pow_left₀ (by norm_num) hN 3)

theorem accurate_readout (hH : H.toLinearMap.IsSymmetric) (hN : 224 ≤ (N:ℝ))
    (hx : 3/4 ≤ magnetization (state N 1 χ))
    (hh : ‖propagator H t - phase w • twist N χ‖ < tolerance N) :
    Accurate H t χ := by
  obtain ⟨ψ,φ,h,k,hd,hψ,hφ⟩ := pair_vectors hH hh
  obtain ⟨he,hb,hg⟩ := tolerance_bound hN
  rw [←hφ] at hx
  obtain ⟨hu,hv,hm⟩ := polarized_pair (by linarith only [hN]) h k hd he hx
  rw [Accurate,←hψ,←hφ]
  refine ⟨(lipschitz hu hv hd he).trans hb,hm.trans hg,?_⟩
  apply (witness H t _).mp
  rw [←hψ]
  exact Direction.attained hu.pos

def Deadline (H : Op N) (T : ℝ) :=
  ∀ χ : ℝ, ∃ t ∈ Set.Ioo 0 T, ∃ w : ℝ, ‖propagator H t - phase w • twist N χ‖ < tolerance N

theorem Joint.deadline {ι : Type*} [Fintype ι]
    {B : OrthonormalBasis ι ℂ (Space N)} {E q : ι → ℝ} {M : ℕ}
    (b : Joint H B E q) (hN : 0 < N) (hg : Gap M E (centeredSquare N q) δ) (hd : 0 < δ)
    (hM : (1-(tolerance N)^2/4)^M < 1/(2*count ι M))
    (hT : 8*count ι M ≤ T*δ) : Deadline H T := by
  intro χ
  obtain ⟨t,ht,hw⟩ := b.waiting hg hd (by unfold tolerance; positivity) hM hT χ
  exact ⟨t,ht,_,hw⟩

theorem scheduled {n : ℕ → ℕ} {A : ∀ k, Op (n k+2)} {T : ℕ → ℝ}
    (hn : Tendsto n atTop atTop) (hA : ∀ k, (A k).toLinearMap.IsSymmetric)
    (hd : ∀ᶠ k in atTop, Deadline (A k) (T k)) {a : ℝ} (ha : a ≠ 0) :
    ∃ t q : ℕ → ℝ, (∀ᶠ k in atTop, t k ∈ Set.Ioo 0 (T k)) ∧
      SharpReadout A t q (1/a^2+a^4/6) := by
  obtain ⟨hx,hc⟩ := ideal_profile hn ha
  let angle k := a*CubicTime.scale (n k)/OAT.particles (n k)
  have hs (k : ℕ) : ∃ t, Deadline (A k) (T k) → t ∈ Set.Ioo 0 (T k) ∧
      ∃ w : ℝ, ‖propagator (A k) t - phase w • twist (n k+2) (angle k)‖ < tolerance (n k+2) := by
    by_cases h : Deadline (A k) (T k)
    · obtain ⟨t,ht,hw⟩ := h (angle k)
      exact ⟨t,fun _ => ⟨ht,hw⟩⟩
    exact ⟨0,fun hh => False.elim (h hh)⟩
  choose t ht using hs
  refine ⟨t,_,hd.mono (fun k hk => (ht k hk).1),approximate hn hx hc ?_⟩
  filter_upwards [hd,(particles_top hn).eventually (eventually_ge_atTop 224),
    hx.eventually_const_lt (by norm_num : (3:ℝ)/4 < 1)] with k hk hN hm
  obtain ⟨w,hw⟩ := (ht k hk).2
  have hp : 224 ≤ ((n k+2:ℕ):ℝ) := by
    simpa only [OAT.particles,Nat.cast_add,Nat.cast_ofNat] using hN
  exact accurate_readout (hA k) hp hm.le hw

end Squeezing.Homogeneous
