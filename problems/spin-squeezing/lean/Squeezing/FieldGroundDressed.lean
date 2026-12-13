module

public import Squeezing.FieldGroundChiralLower

@[expose] public section

/-!
# The smallest field under diagonal conjugation

A bound on the change of the laboratory X operator suffices for
the lower field threshold. The site rotations may be replaced here
by a diagonal unitary with a configuration-dependent phase.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity ChainOperators Exchange ChargeWave Conjecture HybridCasimir
  HybridQuench ChargeTorque
open scoped InnerProductSpace

variable {N : ℕ} {K : Op N} {E e a h q b : ℝ} {ψ g : Space N}

variable (f : Config N → ℝ)

theorem dressed_unit_charge (hg : jz N g = (q:ℂ) • g) :
    jz N (gauge f g) = (q:ℂ) • gauge f g := by
  rw [gauge_charge,hg,map_smul]

theorem dressed_axial (g₀ : Ground K E g) (hg : jz N g = (q:ℂ) • g)
    (gs : Ground (field (dressed f (system K a)) (jx N) h) e ψ) :
    a*‖jz N ψ‖^2 ≤ a*q^2+h*expval (jx N) ψ := by
  have hx : expval (jx N) (gauge f g) = 0 :=
    congrArg Complex.re (charge_orthogonal (dressed_unit_charge f hg) (Commute.one_left _))
  have ht := gs.minimum (gauge f g)
  rw [gauge_norm,g₀.unit,one_pow,mul_one,field_form,hx,dressed_form,gauge_cancel,
    system_energy,g₀.mean,hg,rsmul_norm_sq,g₀.unit] at ht
  have he := gs.mean
  rw [field_form,dressed_form,system_energy,gauge_charge,gauge_norm] at he
  have hl := g₀.minimum (gauge (-f) ψ)
  rw [gauge_norm,gs.unit,one_pow,mul_one] at hl
  linarith only [ht,he,hl]

/-- The order matrix element is estimated before the variational
parameter is chosen. Its relative error stays bounded even as the
parameter tends to zero. -/
theorem dressed_overlap (hf : ‖dressed (-f) (jx N)-jx N‖ ≤ N/16)
    (hu : ‖g‖ = 1) (ho : N/4 ≤ ‖jx N g‖) :
    3*‖jx N g‖^2 ≤ 4*(inner ℂ (gauge f (jx N g)) (jx N (gauge f g))).re := by
  let X := dressed (-f) (jx N)
  have ht : ‖(X-jx N) g‖ ≤ N/16 := by
    simpa only [hu,mul_one] using! ((X-jx N).le_opNorm g).trans
      (mul_le_mul_of_nonneg_right hf (norm_nonneg _))
  have hl := (Complex.abs_re_le_norm (inner ℂ (jx N g) ((X-jx N) g))).trans
    ((norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _)))
  rw [sub_apply,inner_sub_right,Complex.sub_re,norm_square] at hl
  have he : gauge (-f) (jx N (gauge f g)) = X g := by
    unfold X
    rw [dressed_apply,neg_neg]
  rw [←gauge_inner (-f),gauge_cancel,he]
  linarith only [(abs_le.mp hl).1,mul_le_mul_of_nonneg_right ho (norm_nonneg (jx N g))]

theorem dressed_weak (hk : Rotational K) (g₀ : Ground K E g)
    (hg : jz N g = (q:ℂ) • g) (hq : |q| ≤ 1/2)
    (gs : Ground (field (dressed f (system K a)) (jx N) h) e ψ)
    (hf : ‖dressed (-f) (jx N)-jx N‖ ≤ N/16)
    (hn : 0 < (N:ℝ)) (ha : 0 ≤ a) (hh : 0 < h)
    (ho : N/4 ≤ ‖jx N g‖) (hb : 0 < b) (hb' : b ≤ 1) (hs : 2*b*a ≤ h*N) :
    b*N/20 ≤ expval (jx N) ψ := by
  let P := ‖jx N g‖^2
  let s := b/N
  have hP : (N:ℝ)^2/16 ≤ P := by
    unfold P
    linarith only [pow_le_pow_left₀ (by positivity) ho 2]
  have hs0 : 0 < s := div_pos hb hn
  have hsN : s*N = b := div_mul_cancel₀ _ hn.ne'
  have hsa : 2*s*a ≤ h := by
    apply (mul_le_mul_iff_of_pos_right hn).mp
    linarith only [hs,congrArg (fun t => 2*t*a) hsN]
  have h₀ := central_hamiltonian hk g₀ hg hq ha
  have h₁ := dressed_ground f h₀
  have hsign := spin_sign (dressed_charge f (charge hk a))
  have ht := paired_trials h₁ (x_symmetric N) (gauge f (jx N g)) s h
    (gs.minimum _) (hsign.reverse gs _)
  rw [gauge_norm,dressed_form,gauge_cancel] at ht
  have he := double_commutator _ _ _ _ h₀.symmetric (x_symmetric N) h₀.eigen
  rw [central_double hk a hg g₀.unit] at he
  have hcost : expval (system K a) (jx N g) - (E+a*q^2)*P ≤ a*P := by
    unfold P
    linarith only [he,mul_nonneg ha (sq_nonneg q)]
  have henergy : E+a*q^2-e ≤ h*expval (jx N) ψ := by
    have h := h₁.minimum ψ
    rw [gs.unit,one_pow,mul_one] at h
    have h' := gs.mean
    rw [field_form] at h'
    linarith only [h,h']
  have hu : s^2*P ≤ 1/4 := by
    have hX := pow_le_pow_left₀ (norm_nonneg _) (x_norm g₀.unit) 2
    have h₂ : (s*(N:ℝ))^2 ≤ 1 := by
      rw [hsN]
      nlinarith only [hb,hb']
    unfold P
    linarith only [h₂,mul_le_mul_of_nonneg_left hX (sq_nonneg s)]
  have hp : 0 ≤ P := sq_nonneg _
  have hmain : s*P ≤ expval (jx N) ψ * (1+s^2*P) := by
    apply (mul_le_mul_iff_of_pos_left hh).mp
    have hcross := dressed_overlap f hf g₀.unit ho
    rw [show ‖jx N g‖^2 = P from rfl] at ht hcross
    linarith only [ht,mul_le_mul_of_nonneg_right henergy (show 0 ≤ 1+s^2*P by positivity),
      mul_le_mul_of_nonneg_left hcost (sq_nonneg s),
      mul_le_mul_of_nonneg_left hsa (show 0 ≤ s*P by positivity),
      mul_le_mul_of_nonneg_left hcross (show 0 ≤ h*s by positivity)]
  have hM := hsign.mean_nonneg gs hh
  linarith only [hmain,mul_le_mul_of_nonneg_left hu hM,
    mul_le_mul_of_nonneg_left hP hs0.le,congrArg (fun t : ℝ => t*N) hsN]

theorem dressed_even (hk : Rotational K) (hN : Even N)
    (gs : Ground (field (dressed f (system K a)) (jx N) h) e ψ)
    (ha : 0 < a) (hh : 0 ≤ h) :
    a*expval (jx N) ψ ≤ h*(N:ℝ)^2 := by
  obtain ⟨E,q,g,g₀,hg,hq⟩ := central_ground hk
  have hp := central_parity hg g₀.unit hq
  rw [parityCost,ite_eq_left hN] at hp
  exact contrast_from_charge gs.unit ha hh (by
    linarith only [dressed_axial f g₀ hg gs, mul_nonpos_of_nonneg_of_nonpos ha.le hp])

theorem dressed_odd_state (hk : Rotational K) (hN : Odd N)
    (g₀ : Ground K E g) (hg : jz N g = (q:ℂ) • g) (hq : |q| ≤ 1/2)
    (hf : ‖dressed (-f) (jx N)-jx N‖ ≤ N/16)
    (hn : 0 < (N:ℝ)) (ha : 0 ≤ a) (ho : N/4 ≤ ‖jx N g‖) :
    ∃ v, Ground (dressed f (system K a)) (E+a/4) v ∧ N/10 ≤ expval (jx N) v ∧
      expval (jz N) v = 0 ∧ variance (jz N) v = 1/4 ∧ squeezeWitness v (25/N) := by
  obtain ⟨v,gv,hz,hV,hM,hP⟩ := odd_superposition hk hN g₀ hg hq ha
  have hm : (1/10+1/16)*N ≤ expval (jx N) v := by
    apply le_of_sq_le_sq _ hM.le
    linarith only [hP, pow_le_pow_left₀ (by positivity) ho 2,sq_nonneg (N:ℝ)]
  have hd := (abs_le.mp ((abs_form_bound (dressed (-f) (jx N)-jx N) v).trans
    (mul_le_mul_of_nonneg_right hf (sq_nonneg ‖v‖)))).1
  rw [gv.unit,one_pow,mul_one,expval,sub_apply,inner_sub_right,Complex.sub_re] at hd
  have hm' : N/10 ≤ expval (jx N) (gauge f v) := by
    change -(N/16) ≤ expval (dressed (-f) (jx N)) v - expval (jx N) v at hd
    rw [dressed_form,neg_neg] at hd
    linarith only [hm,hd]
  have hz' : expval (jz N) (gauge f v) = 0 := by
    rw [expval,gauge_charge,gauge_inner]
    exact hz
  have hV' : variance (jz N) (gauge f v) = 1/4 := by
    rw [variance,hz',expval_square (z_symmetric N),gauge_charge,gauge_norm]
    rwa [variance,hz,expval_square (z_symmetric N)] at hV
  have hm0 := (show 0 < (N:ℝ)/10 by positivity).trans_le hm'
  refine ⟨gauge f v,dressed_ground f gv,hm',hz',hV',axial_witness (by positivity) hm0 hz' ?_⟩
  rw [hV',div_mul_eq_mul_div,le_div_iff₀ hn]
  linarith only [pow_le_pow_left₀ (by positivity) hm' 2]

theorem dressed_odd (hk : Rotational K) (hN : Odd N)
    (g₀ : Ground K E g) (hg : jz N g = (q:ℂ) • g) (hq : |q| ≤ 1/2)
    (gs : Ground (field (dressed f (system K a)) (jx N) h) e ψ)
    (hf : ‖dressed (-f) (jx N)-jx N‖ ≤ N/16)
    (hn : 0 < (N:ℝ)) (ha : 0 ≤ a) (hh : 0 < h) (ho : N/4 ≤ ‖jx N g‖) :
    N/10 ≤ expval (jx N) ψ := by
  obtain ⟨v,gv,hx,_⟩ := dressed_odd_state f hk hN g₀ hg hq hf hn ha ho
  have gv' : Ground (field (dressed f (system K a)) (jx N) 0) (E+a/4) v := by
    simpa [field] using gv
  exact hx.trans (ground_monotone gv' gs hh)

end Squeezing.FieldGround
