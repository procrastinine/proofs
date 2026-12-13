module

public import Squeezing.FieldGroundOrder

@[expose] public section

/-!
# A fully aligned edge obstructs squeezing in every positive field

If a completely polarized vector is already a ground vector, the field
can lower the energy by its entire operator norm. This forces saturation
of the spin in every field ground vector. The Casimir bound then forces
the coherent variance for every perpendicular direction.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity ChainOperators Exchange Conjecture HybridCasimir Filter FieldRotation
open scoped InnerProductSpace Topology

variable {N : ℕ} {H : Op N} {E e h q : ℝ} {ψ : Space N}

theorem aligned_mean (N : ℕ) : expval (jx N) (plusX N) = N/2 := by
  have hx : jx N (plusX N) = (((N:ℝ)/2:ℝ):ℂ) • plusX N := by push_cast; exact jx_plusX _
  exact HybridGibbs.level_expval _ _ _ (plusX_norm N) hx

theorem saturated_field (g₀ : Ground H E (plusX N))
    (gs : Ground (field H (jx N) h) e ψ) (hh : 0 < h) : expval (jx N) ψ = N/2 := by
  have ht := gs.minimum (plusX N)
  rw [plusX_norm,one_pow,mul_one,field_form,g₀.mean,aligned_mean] at ht
  have he := gs.mean
  rw [field_form] at he
  have hl := g₀.minimum ψ
  rw [gs.unit,one_pow,mul_one] at hl
  refine le_antisymm (abs_le.mp (mean_magnitude ψ gs.unit)).2 ?_
  apply (mul_le_mul_iff_of_pos_left hh).mp
  linarith only [ht,he,hl]

theorem saturated_moments (hu : ‖ψ‖ = 1) (hx : expval (jx N) ψ = N/2) :
    jy N ψ = (-Complex.I) • jz N ψ ∧ expval (jy N) ψ = 0 ∧
    expval (jz N) ψ = 0 ∧ ‖jz N ψ‖^2 = N/4 := by
  have hb := HybridCap.casimir_upper ψ hu
  rw [casimir_form] at hb
  change ‖jx N ψ‖^2 + ‖jy N ψ‖^2 + ‖jz N ψ‖^2 ≤ _ at hb
  have hP : N/2 ≤ ‖jx N ψ‖ := hx.symm.le.trans ((le_abs_self _).trans (mean_le_norm _ hu))
  have ht := raise_x_norm ψ
  rw [hx] at ht
  have hz : ‖(jy N + Complex.I • jz N) ψ‖^2 = 0 := by
    apply le_antisymm _ (sq_nonneg _)
    linarith only [ht,hb,pow_le_pow_left₀ (by positivity) hP 2]
  have hy : jy N ψ = (-Complex.I) • jz N ψ := by
    have h : (jy N + Complex.I • jz N) ψ = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left h
  have hreal (A : Op N) (hs : A.toLinearMap.IsSymmetric) :
      (inner ℂ ψ (A ψ)).im = 0 := by
    apply Complex.conj_eq_iff_im.mp
    rw [inner_conj_symm]
    exact hs _ _
  have hY := hreal _ (y_symmetric N)
  have hQ := hreal _ (z_symmetric N)
  rw [hy,inner_smul_right,neg_mul,Complex.neg_im,Complex.I_mul_im] at hY
  refine ⟨hy,?_,neg_eq_zero.mp hY,?_⟩
  · rw [expval,hy,inner_smul_right,neg_mul,Complex.neg_re,Complex.I_mul_re,hQ]
    norm_num
  · rw [hy,norm_smul,norm_neg,Complex.norm_I,one_mul] at ht
    linarith only [ht,hz]

/-- The shot-noise bound applies to the full readout definition. -/
theorem saturated_floor (hu : ‖ψ‖ = 1) (hx : expval (jx N) ψ = N/2)
    (hw : squeezeWitness ψ q) : 1 ≤ q := by
  obtain ⟨hy,hY,hQ,hV⟩ := saturated_moments hu hx
  obtain ⟨hM,u,v,w,ha,hp,h⟩ := hw
  rw [hx,hY,hQ] at hM hp h
  have hN : 0 < (N:ℝ) := by nlinarith [Nat.cast_nonneg (α:=ℝ) N]
  have hu' : u = 0 := by
    have hmul : u*(N/2) = 0 := by linarith only [hp]
    exact (mul_eq_zero.mp hmul).resolve_right (by positivity)
  subst u
  have hn : ‖(w:ℂ)-(v:ℂ)*Complex.I‖^2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.sub_im,Complex.mul_I_re,Complex.mul_I_im,
      Complex.ofReal_re,Complex.ofReal_im]
    linarith only [ha]
  have hA : spin 0 v w ψ = ((w:ℂ)-(v:ℂ)*Complex.I) • jz N ψ := by
    rw [spin_components,add_apply,add_apply,smul_apply,smul_apply,smul_apply,hy]
    module
  change (N:ℝ)*variance (spin 0 v w) ψ ≤ _ at h
  rw [variance,expval_square (spin_symmetric N 0 v w),spin_mean,hY,hQ,hA,norm_smul,
    mul_pow,hn,hV] at h
  apply (mul_le_mul_iff_of_pos_right (sq_pos_of_pos hN)).mp
  linarith only [h]

theorem saturated_witness (hn : 0 < (N:ℝ)) (hu : ‖ψ‖ = 1)
    (hx : expval (jx N) ψ = N/2) : squeezeWitness ψ 1 := by
  obtain ⟨_,_,hQ,hV⟩ := saturated_moments hu hx
  refine axial_witness zero_le_one (hx.symm ▸ (by positivity : 0 < (N:ℝ)/2)) hQ ?_
  rw [variance,expval_square (z_symmetric N),hQ,hV,hx]
  ring_nf
  exact le_rfl

variable {f : Family}

def AlignedEdge (f : Family) : Prop :=
  ∀ᶠ k in atTop, ∃ E, Ground (f.H k) E (plusX (f.sites k))

theorem AlignedEdge.broken (ha : AlignedEdge f) : Broken f := by
  refine ⟨1/2,by norm_num,?_⟩
  intro h hh
  filter_upwards [ha] with k hk
  obtain ⟨E,g₀⟩ := hk
  intro e ψ gs
  linarith only [saturated_field g₀ gs hh]

theorem AlignedEdge.not_selectable (ha : AlignedEdge f) : ¬ Selectable f := by
  rintro ⟨h,hh,m,q,_,hq,hw⟩
  have hu := hq.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨k,⟨hk,hk'⟩,hs,hq'⟩ := ((ha.and hh).and (hw.and hu)).exists
  obtain ⟨_,g₀⟩ := hk
  obtain ⟨_,_,gs,_,hread⟩ := hs
  exact (not_lt_of_ge (saturated_floor gs.unit (saturated_field g₀ gs hk') hread)) hq'

end Squeezing.FieldGround
