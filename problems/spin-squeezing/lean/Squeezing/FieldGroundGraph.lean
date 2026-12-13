module

public import Squeezing.FieldGroundCentral
public import Squeezing.PolarizedThermal

@[expose] public section

/-!
# A signed exchange graph with a collective easy plane

The total negative exchange may be extensive. Positive exchange and the
geometry are unrestricted. A comparison with the fully aligned product
forces macroscopic total spin in the rotationally invariant part of the
Hamiltonian. A central charge state then gives the field response on the
full qubit space.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert ChainOperators HybridGibbs Exchange HybridCasimir
  ChargeTorque Conjecture Polarized HybridQuench Parity
open scoped InnerProductSpace

variable {N : ℕ} {κ E e q : ℝ} {g ψ : Space N}

def parityCost (N : ℕ) : ℝ := if Even N then 0 else 1/4

theorem central_parity (hg : jz N g = (q : ℂ) • g) (hu : ‖g‖ = 1)
    (hq : |q| ≤ 1/2) : q^2 ≤ parityCost N := by
  unfold parityCost
  split
  · rename_i he
    obtain ⟨k,hk⟩ := he
    obtain ⟨x,hx⟩ := actual_charge hg hu
    obtain ⟨n,hn⟩ := charge_difference x (HybridMatch.spins N k)
    have hy : SpinBath.bathCharge (HybridMatch.spins N k) = 0 := by
      change (∑ i, if HybridMatch.spins N k i then (1:ℝ) else -1) = 0
      rw [HybridMatch.spin_sum (by omega)]
      have hsize : (N:ℝ) = k+k := by exact_mod_cast hk
      linarith
    rw [hx,hy,zero_div,sub_zero] at hn
    obtain ⟨hl,hr⟩ := abs_le.mp hq
    have hp : n < 1 := by exact_mod_cast (show (n:ℝ) < 1 by linarith)
    have hm : -1 < n := by exact_mod_cast (show (-1:ℝ) < n by linarith)
    rw [hn,show n = 0 by omega]
    norm_num
  · nlinarith [abs_nonneg q, sq_abs q]

theorem parityCost_nonneg (N : ℕ) : 0 ≤ parityCost N := by unfold parityCost; split <;> norm_num

variable {Edge : Type*} [Fintype Edge] (l r : Edge → Fin N) (J : Edge → ℝ)

theorem magnet_system (κ : ℝ) :
    magnet l r J κ = system (reward (exchange l r J) (κ/N)) (κ/N) := by
  rw [magnet, xy_split, ←add_assoc, neg_div]
  rfl

theorem magnet_order (hn : 0 < (N:ℝ)) (hk : 0 < κ)
    (hmass : negativeMass J ≤ κ*N/16)
    (g₀ : Ground (reward (exchange l r J) (κ/N)) E g)
    (hg : jz N g = (q : ℂ) • g) (hq : |q| ≤ 1/2) :
    1/16*(N:ℝ)^2 ≤ ‖jx N g‖^2 := by
  have hN : 0 < N := by exact_mod_cast hn
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h := g₀.minimum (plusX N)
  rw [plusX_norm, one_pow, mul_one] at h
  have ht := Polarized.energy hN l r J κ
  rw [magnet_system,system_energy] at ht
  have he := g₀.mean
  rw [reward_form,casimir_form,equal_planar hg] at he
  have hd : 0 < κ / N := div_pos hk hn
  have hsize : κ/N * (N:ℝ)^2 = κ*N := by field_simp
  apply (mul_le_mul_iff_of_pos_left hd).mp
  linarith only [h,ht,he,hmass,hsize,(exchange_bounds l r J g g₀.unit).1,
    mul_nonneg hd.le (sq_nonneg ‖jz N (plusX N)‖),
    mul_le_mul_of_nonneg_left (central_energy hg g₀.unit hq) hd.le,
    show κ/N ≤ κ from div_le_self hk.le h1]

/-- Every ground vector at the stated field has macroscopic contrast and a
bounded axial second moment. -/
theorem magnet_response (hn : 0 < (N:ℝ)) (hk : 0 < κ)
    (hmass : negativeMass J ≤ κ*N/16)
    (gs : Ground (field (magnet l r J κ) (jx N) (κ/(N:ℝ)^2)) e ψ) :
    (N:ℝ)/17 ≤ expval (jx N) ψ ∧
      (N:ℝ)*‖jz N ψ‖^2 ≤ N*parityCost N + expval (jx N) ψ := by
  let K := reward (exchange l r J) (κ/N)
  have hK : Rotational K := reward_rotational (Rotational.exchange l r J) _
  obtain ⟨E,q,g,g₀,hg,hq⟩ := central_ground hK
  have horder := magnet_order l r J hn hk hmass g₀ hg hq
  have he : Ground (scaledField (system K (κ/N)) (κ/N) 1) e ψ := by
    rw [scaledField, one_mul, show κ/N/N = κ/(N:ℝ)^2 by field_simp]
    rwa [magnet_system] at gs
  have ht := central_response hK g₀ hg hq he hn (div_pos hk hn) (by norm_num : (0:ℝ)<1/16)
    (by norm_num : (0:ℝ)<1) le_rfl horder
  constructor
  · have h := ht.1
    norm_num [fraction] at h
    linarith
  · linarith only [central_axial hK g₀ hg hq he hn (div_pos hk hn),
      mul_le_mul_of_nonneg_left (central_parity hg g₀.unit hq) hn.le]

theorem allX_twice (v : Space N) : allX N (allX N v) = v := by
  apply PiLp.ext
  intro x
  change v (complement (complement x)) = v x
  exact congrArg (fun y : Config N => v y) (show complement (complement x) = x by
    funext i; simp [complement])

theorem allX_jx (v : Space N) : allX N (jx N v) = jx N (allX N v) := by
  simp only [jx,sum_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change allX N ((1/2:ℂ) • flipUnitary i v) = (1/2:ℂ) • flipUnitary i (allX N v)
  rw [map_smul, allX_flip]

theorem allX_exchange (v : Space N) :
    allX N (exchange l r J v) = exchange l r J (allX N v) := by
  have hp (p : Equiv.Perm (Fin N)) : allX N (permutation p v) = permutation p (allX N v) := rfl
  simp only [exchange,sum_apply,smul_apply,sub_apply,one_apply_eq_self,map_sum,map_smul,map_sub,hp]

theorem allX_magnet (κ h : ℝ) (v : Space N) :
    allX N (field (magnet l r J κ) (jx N) h v) =
      field (magnet l r J κ) (jx N) h (allX N v) := by
  let Y := transverse N 1 0
  have hy : allX N (Y (Y v)) = Y (Y (allX N v)) := by
    rw [allX_transverse, allX_transverse, map_neg, neg_neg]
  change allX N (exchange l r J v + ((-κ/N : ℝ):ℂ) • (jx N (jx N v) + Y (Y v)) -
      (h:ℂ) • jx N v) =
    exchange l r J (allX N v) + ((-κ/N : ℝ):ℂ) •
      (jx N (jx N (allX N v)) + Y (Y (allX N v))) - (h:ℂ) • jx N (allX N v)
  rw [map_sub,map_add,map_smul,map_add,map_smul,allX_exchange,allX_jx,allX_jx,hy]

/-- A spin-reversal eigenstate can be chosen in a degenerate ground space. -/
theorem parity_ground {H : Op N} (hs : H.toLinearMap.IsSymmetric)
    (hh : ∀ w, allX N (H w) = H (allX N w)) :
    ∃ e ψ, Ground H e ψ ∧ ∀ u v, expval (transverse N u v) ψ = 0 := by
  obtain ⟨e,w,g₀⟩ := ground_exists hs
  have hpar : ∃ ψ, Ground H e ψ ∧ (allX N ψ = ψ ∨ allX N ψ = -ψ) := by
    by_cases hz : w + allX N w = 0
    · exact ⟨w,g₀,Or.inr (eq_neg_of_add_eq_zero_right hz)⟩
    let z := w + allX N w
    let ψ := ((‖z‖⁻¹ : ℝ) : ℂ) • z
    have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have he : H z = (e:ℂ) • z := by
      unfold z
      rw [map_add, ←hh, g₀.eigen, map_smul, smul_add]
    refine ⟨ψ,⟨hs,?_,?_,g₀.minimum⟩,Or.inl ?_⟩
    · unfold ψ
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
        inv_mul_cancel₀ hnorm.ne']
    · unfold ψ
      rw [map_smul, he, smul_comm]
    · unfold ψ z
      rw [map_smul, map_add, allX_twice, add_comm w]
  obtain ⟨v,gv,hv⟩ := hpar
  refine ⟨e,v,gv,?_⟩
  intro u w
  have h := (allX N).inner_map_map v (transverse N u w v)
  rw [allX_transverse] at h
  have hz : -inner ℂ v (transverse N u w v) = inner ℂ v (transverse N u w v) := by
    rcases hv with hv|hv
    · rwa [hv,inner_neg_right] at h
    · rwa [hv,map_neg,neg_neg,inner_neg_left] at h
  have ht := congrArg Complex.re hz
  rw [Complex.neg_re] at ht
  unfold expval
  linarith

/-- An unconditional graph theorem. For even N the coefficient of 1/N is
17. For odd N the central charge contributes an additional 289/4. -/
theorem magnet_squeezing (hn : 0 < (N:ℝ)) (hk : 0 < κ)
    (hmass : negativeMass J ≤ κ*N/16) :
    ∃ e ψ, Ground (field (magnet l r J κ) (jx N) (κ/(N:ℝ)^2)) e ψ ∧
    (N:ℝ)/17 ≤ expval (jx N) ψ ∧ (∀ u v, expval (transverse N u v) ψ = 0) ∧
    squeezeWitness ψ ((17+289*parityCost N)/N) := by
  have hs : (field (magnet l r J κ) (jx N) (κ/(N:ℝ)^2)).toLinearMap.IsSymmetric :=
    (hybrid_symm l r J κ).sub (LinearMap.IsSymmetric.smul
      (Complex.conj_ofReal (κ/(N:ℝ)^2)) (x_symmetric N))
  obtain ⟨e,ψ,gs,hz⟩ := parity_ground hs (allX_magnet l r J κ _)
  obtain ⟨hx,hq⟩ := magnet_response l r J hn hk hmass gs
  have hzero : expval (jz N) ψ = 0 := by rw [←PathQuench.transverse_z]; exact hz 0 1
  have hm : 0 < expval (jx N) ψ := (by positivity : 0 < (N:ℝ)/17).trans_le hx
  have hp := parityCost_nonneg N
  refine ⟨e,ψ,gs,hx,hz,axial_witness (by positivity) hm hzero ?_⟩
  rw [variance, hzero, expval_square (z_symmetric N)]
  have hX : (N:ℝ) ≤ 17 * expval (jx N) ψ := by linarith
  have h1 := mul_le_mul_of_nonneg_right hX hp
  have h2 := mul_le_mul_of_nonneg_right hX hm.le
  have h3 := mul_le_mul_of_nonneg_right h2 hp
  have h4 := mul_le_mul_of_nonneg_left hq hn.le
  have h5 := mul_le_mul_of_nonneg_left h1 hn.le
  rw [div_mul_eq_mul_div, le_div_iff₀ hn]
  linarith only [h2,h3,h4,h5]

end Squeezing.FieldGround
