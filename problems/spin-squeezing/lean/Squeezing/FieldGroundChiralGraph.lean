module

public import Squeezing.FieldGroundChiral
public import Squeezing.PolarizedCasimir

@[expose] public section

/-!
# Exchange with bond phases and a uniform Ising interaction

On a bond between oppositely rotated sites, the exchange term acquires
a relative phase. The graph and the rotation signs may both be arbitrary.
The trial below uses the exact total spin of the aligned product, so
the rotational Hamiltonian only needs to have this product as one ground
vector. No collective planar interaction is required.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity ChainOperators Exchange ChargeWave Conjecture HybridCasimir
  HybridQuench ChargeTorque HybridGibbs
open scoped InnerProductSpace

variable {N : ℕ} {E e a h κ : ℝ} {K : Op N} {ψ : Space N}

theorem chiral_split (b : Fin N → Bool) (θ : ℝ) (K : Op N) (a : ℝ) :
    chiral b θ K a = system (dressed (angles b θ) K) a := by
  let f := angles b θ
  apply ContinuousLinearMap.ext
  intro v
  change gauge f (K (gauge (-f) v) + (a:ℂ) • jz N (jz N (gauge (-f) v))) =
    gauge f (K (gauge (-f) v)) + (a:ℂ) • jz N (jz N v)
  rw [map_add,map_smul,gauge_charge,gauge_charge,gauge_inverse]

theorem ground_of_minimum (hs : K.toLinearMap.IsSymmetric)
    (hl : ∀ w, E*‖w‖^2 ≤ expval K w)
    (hg : ‖g‖ = 1) (he : expval K g = E) : Ground K E g := by
  let B := above K E
  have hp (w : Space N) : 0 ≤ expval B w := by
    rw [show B = _ from rfl, above_form]
    exact sub_nonneg.mpr (hl _)
  have hz : expval B g = 0 := by
    rw [show B = _ from rfl,above_form,he,hg,one_pow,mul_one,sub_self]
  have ht := form_cauchy (above_symmetric hs E) hp g (B g)
  rw [hz,Real.sqrt_zero,mul_zero,norm_square] at ht
  have hb : B g = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (B g)])
  have hc : K g - (E:ℂ) • g = 0 := hb
  exact ⟨hs,hg,sub_eq_zero.mp hc,hl⟩

theorem aligned_central (hk : Rotational K) (g₀ : Ground K E (plusX N))
    (hn : 0 < (N:ℝ)) :
    ∃ (q : ℝ) (g : Space N), Ground K E g ∧ jz N g = (q:ℂ) • g ∧ |q| ≤ 1/2 ∧
      N/4 ≤ ‖jx N g‖ := by
  obtain ⟨t,q,g,hg,hq,hsmall⟩ := central_ground (reward_rotational hk 1)
  have ht := hg.minimum (plusX N)
  rw [plusX_norm,one_pow,mul_one,reward_form,g₀.mean,
    HybridGibbs.level_expval _ _ _ g₀.unit (casimir_plusX N)] at ht
  have h := g₀.minimum g
  rw [hg.unit,one_pow,mul_one] at h
  have he := hg.mean
  rw [reward_form] at he
  have hspin : N*((N:ℝ)+2)/4 ≤ expval (casimir N) g := by linarith only [he,h,ht]
  refine ⟨q,g,ground_of_minimum hk.symmetric g₀.minimum hg.unit ?_,hq,hsmall,?_⟩
  · linarith only [he,h,ht,HybridCap.casimir_upper g hg.unit]
  · have hn' : (1:ℝ) ≤ N := by
      exact_mod_cast (show 1 ≤ N from Nat.succ_le_of_lt (by exact_mod_cast hn))
    rw [casimir_form,equal_planar hq] at hspin
    apply le_of_sq_le_sq _ (norm_nonneg _)
    nlinarith only [hspin,hn',central_energy hq hg.unit hsmall]

theorem aligned_trial (hk : Rotational K) (g₀ : Ground K E (plusX N))
    (hn : 0 < (N:ℝ)) (ha : 0 ≤ a) :
    ∃ v, ‖v‖ = 1 ∧ expval (system K a) v - E ≤ 3*a ∧ N/4 ≤ expval (jx N) v := by
  obtain ⟨q,g,hg,hq,hsmall,hx⟩ := aligned_central hk g₀ hn
  have hp := (show 0 < (N:ℝ)/4 by positivity).trans_le hx
  obtain ⟨hu,hw⟩ := balanced_moments hq hg.unit hp
  refine ⟨balanced g,hu,?_,hx.trans_eq hw.symm⟩
  have hv := level_expval _ _ _ hu (balanced_preserves_energy hk hg.eigen)
  have hz : ‖jz N (balanced g)‖ ≤ 3/2 :=
    (balanced_charge_norm hq hg.unit hp).trans (by linarith only [hsmall])
  rw [system_energy]
  linarith only [hv,ha,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 2) ha]

theorem chiral_aligned (b : Fin N → Bool) (θ : ℝ)
    (hk : Rotational K) (g₀ : Ground K E (plusX N))
    (gs : Ground (field (chiral b θ K a) (jx N) h) e ψ)
    (hn : 0 < (N:ℝ)) (ha : 0 ≤ a) (hh : 0 < h) (hθ : |θ| ≤ 1/8)
    (hs : 48*a ≤ h*N) :
    N/8 ≤ expval (jx N) ψ ∧ ‖jz N ψ‖^2 ≤ 2*N*ratio N a h+6 ∧
      squeezeWitness ψ (chiralCost N a h (1/8)) := by
  obtain ⟨v,hv,hcost,hx⟩ := aligned_trial hk g₀ hn ha
  obtain ⟨hM,hV,hw⟩ := chiral_response b θ hk g₀ gs hn ha hh (by norm_num : (0:ℝ)<1/8)
    hθ (by norm_num) hv hcost (by linarith only [hx]) (by linarith only [hs])
  exact ⟨by linarith only [hM], by linarith only [hV],hw⟩

variable {Edge : Type*} [Fintype Edge] (l r : Edge → Fin N) (J : Edge → ℝ)

theorem exchange_aligned (hJ : ∀ i, 0 ≤ J i) :
    Ground (exchange l r J) 0 (plusX N) := by
  refine ⟨(Rotational.exchange l r J).symmetric,plusX_norm N,?_,?_⟩
  · rw [HybridQuench.exchange_kills_symmetric l r J _ (fun _ _ => rfl),
      Complex.ofReal_zero,zero_smul]
  · intro v
    rw [zero_mul]
    exact exchange_nonnegative l r J hJ v

/-- Arbitrary ferromagnetic exchange, arbitrary signs of the local
rotation angle and a collective Ising interaction. -/
theorem chiral_exchange (b : Fin N → Bool) (θ : ℝ) (hJ : ∀ i, 0 ≤ J i)
    (gs : Ground (field (chiral b θ (exchange l r J) a) (jx N) h) e ψ)
    (hn : 0 < (N:ℝ)) (ha : 0 ≤ a) (hh : 0 < h) (hθ : |θ| ≤ 1/8)
    (hs : 48*a ≤ h*N) :
    N/8 ≤ expval (jx N) ψ ∧ ‖jz N ψ‖^2 ≤ 2*N*ratio N a h+6 ∧
      squeezeWitness ψ (chiralCost N a h (1/8)) :=
  chiral_aligned b θ (Rotational.exchange l r J) (exchange_aligned l r J hJ)
    gs hn ha hh hθ hs

/-- A collective easy plane allows a nonzero density of exchange terms
of either sign. The arbitrary rotation signs apply to the entire magnet. -/
theorem chiral_signed (b : Fin N → Bool) (θ : ℝ) (hk : 0 < κ)
    (hmass : Polarized.negativeMass J ≤ κ*N/16)
    (gs : Ground (field (dressed (angles b θ) (Polarized.magnet l r J κ)) (jx N) h) e ψ)
    (hn : 0 < (N:ℝ)) (hh : 0 < h) (hθ : |θ| ≤ 1/8) (hs : 48*(κ/N) ≤ h*N) :
    N/8 ≤ expval (jx N) ψ ∧ ‖jz N ψ‖^2 ≤ 2*N*ratio N (κ/N) h+6 ∧
      squeezeWitness ψ (chiralCost N (κ/N) h (1/8)) := by
  let K := reward (exchange l r J) (κ/N)
  have hK : Rotational K := reward_rotational (Rotational.exchange l r J) _
  obtain ⟨E,q,g,g₀,hg,hq⟩ := central_ground hK
  have horder := magnet_order l r J hn hk hmass g₀ hg hq
  rw [magnet_system] at gs
  obtain ⟨hM,hV,hw⟩ := chiral_central b θ hK g₀ hg hq gs hn (div_pos hk hn).le hh
    (by norm_num : (0:ℝ)<1/8) hθ (by norm_num) (by linarith only [horder]) (by linarith only [hs])
  exact ⟨by linarith only [hM], by linarith only [hV],hw⟩

end Squeezing.FieldGround
