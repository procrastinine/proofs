module

public import Squeezing.WardInterface
public import Squeezing.FieldGroundWellScale
public import Squeezing.FieldGroundHistory

@[expose] public section

/-!
# Consequences of a uniform axial energy bound

A supporting parabola for all source strengths gives operator stiffness
in zero field by charge conservation. In a transverse field the same
bound controls the noise by the Ward identity. This permits a direct
test of symmetry breaking without reference to a rotational multiplet.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity ChainOperators Exchange Conjecture Filter
open scoped InnerProductSpace Topology

variable {N : ℕ} {H : Op N} {E e h m χ : ℝ} {v ψ : Space N}

/-- A uniform supporting parabola in the axial source, including the
zero transverse field. -/
def AxialControl (H : Op N) (χ : ℝ) : Prop :=
  ∀ h : ℝ, 0 ≤ h → ∀ E ψ, Ground (field H (jx N) h) E ψ →
    ∀ u w, (E-χ*N/2*u^2)*‖w‖^2 ≤ expval (field (field H (jx N) h) (jz N) u) w

theorem AxialControl.of_interface {n : ℕ} {ι : Type*} [Fintype ι]
    (p : Halves (Space N) (Space n)) (J t : ι → ℝ)
    (r : ∀ h : ℝ, Halves.Interface p (field H (jx N) h) (jz N) J t)
    (hw : Halves.weight J t ≤ χ*N) : AxialControl H χ := by
  intro h _ E ψ g u w
  linarith only [(r h).parabola g.minimum u w,mul_le_mul_of_nonneg_right hw
    (show 0 ≤ u^2*‖w‖^2 by positivity)]

theorem AxialControl.susceptibility (r : AxialControl H χ)
    (g : Ground (field H (jx N) h) E ψ) (hh : 0 ≤ h) :
    SusceptibilityBound (field H (jx N) h) (jz N) E (χ*N) := by
  intro c hc
  refine Eventually.of_forall fun u w => ?_
  linarith only [r h hh E ψ g u w,mul_le_mul_of_nonneg_right hc.le
    (show 0 ≤ u^2*‖w‖^2 by positivity)]

theorem AxialControl.stiff (r : AxialControl H χ) (hc : Commute H (jz N))
    (g : Ground H E v) (hχ : 0 < χ) (hn : 0 < (N:ℝ)) :
    Stiff H E (1/(2*χ)) 0 := by
  have hH : field H (jx N) 0 = H := by simp [field]
  have hg : Ground (field H (jx N) 0) E v := by rwa [hH]
  have hp := r 0 le_rfl E v hg
  rw [hH] at hp
  have hd : Module.finrank ℂ (Space N) = 2^N := by simp [Space,finrank_euclideanSpace,Config]
  obtain ⟨B,t,q,_,ht,hq,_⟩ := Axial.triple_basis hd H (jz N) H g.symmetric (z_symmetric N)
    g.symmetric hc (Commute.refl _) hc.symm
  have hs (i) : 1/(2*χ)*(q i)^2 ≤ N*(t i-E) := by
    have hu := B.norm_eq_one i
    have h := hp (q i/(χ*N)) (B i)
    rw [hu,one_pow,mul_one,field_form,
      HybridGibbs.level_expval _ _ _ hu (ht i),HybridGibbs.level_expval _ _ _ hu (hq i)] at h
    field_simp at h ⊢
    linarith only [h]
  have hqq (i) : ((jz N)^2) (B i) = (((q i)^2:ℝ):ℂ) • B i := by
    change jz N (jz N (B i)) = _
    rw [hq,map_smul,hq,smul_smul,Complex.ofReal_pow,sq]
  intro w hw
  have hnw := B.sum_sq_norm_inner_right w
  rw [hw,one_pow] at hnw
  rw [←ChargeTorque.z_square,diagonal_form ((jz N)^2) B (fun i => (q i)^2) hqq,
    diagonal_form H B t ht,add_zero,show E = E*∑ i, ‖inner ℂ (B i) w‖^2 by rw [hnw,mul_one],
    Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  linarith only [mul_le_mul_of_nonneg_right (hs i) (sq_nonneg ‖inner ℂ (B i) w‖)]

theorem AxialControl.lower (r : AxialControl H χ) (hc : Commute H (jz N))
    (g₀ : Ground H E v) (g : Ground (field H (jx N) h) e ψ)
    (hχ : 0 < χ) (hn : 0 < (N:ℝ)) (hh : 0 < h)
    (hx : m*N ≤ expval (jx N) ψ) : m/(2*χ) ≤ h*(N:ℝ)^2 := by
  have hs := r.stiff hc g₀ hχ hn
  have hv := hs v g₀.unit
  rw [g₀.mean,sub_self,mul_zero,add_zero] at hv
  have hz : jz N v = ((0:ℝ):ℂ) • v := by
    rw [Complex.ofReal_zero,zero_smul]
    by_contra! h
    exact not_lt.mpr hv (mul_pos (by positivity) (sq_pos_of_pos (norm_pos_iff.mpr h)))
  have hx₀ : expval (jx N) v = 0 := congrArg Complex.re
    (charge_orthogonal hz (Commute.one_left _))
  have ht := g.minimum v
  rw [g₀.unit,one_pow,mul_one,field_form,g₀.mean,hx₀,mul_zero,sub_zero] at ht
  have he := g.mean
  rw [field_form] at he
  have hb : (1/(2*χ))/N * ‖jz N ψ‖^2 ≤ h*expval (jx N) ψ := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hn]
    linarith only [hs ψ g.unit,mul_le_mul_of_nonneg_left ht hn.le,
      congrArg (fun x : ℝ => N*x) he]
  refine le_trans ?_ (contrast_from_charge g.unit (by positivity) hh.le hb)
  field_simp
  linarith only [hx]

theorem AxialControl.readout (r : AxialControl H χ) (hc : Commute H (jz N))
    (g : Ground (field H (jx N) h) e ψ)
    (hn : 0 < (N:ℝ)) (hh : 0 < h) (hm : 0 < m)
    (hx : m*N ≤ expval (jx N) ψ) :
    squeezeWitness ψ (Real.sqrt (χ*h/(4*m^3))) := by
  obtain ⟨hz,hv,hq⟩ := field_noise hc (spin_frequency N) (z_symmetric N) g
    (r.susceptibility g hh.le)
  refine axial_witness (Real.sqrt_nonneg _) ((mul_pos hm hn).trans_le hx) hz ?_
  rw [hv]
  refine cost_bound (χ:=χ) (h:=h) hn hm hx (Real.sqrt_nonneg _) ?_ ?_
  · rw [mul_comm (4*m^3),Real.sq_sqrt']
    exact (div_le_iff₀ (by positivity : 0 < 4*m^3)).mp (le_max_left _ _)
  rw [←pow_mul]
  exact hq

open FieldRotation

theorem x_quarter_turn (w : Space N) :
    jx N (rot (-(Real.pi/2)) w) = rot (-(Real.pi/2)) (jy N w) := by
  have h := spin_rotate (-(Real.pi/2)) 0 1 0 w
  have ht (v : Space N) : transverse N 0 0 v = 0 := by
    rw [HybridCasimir.transverse_split]
    change ((0:ℝ):ℂ) • transverse N 1 0 v + ((0:ℝ):ℂ) • jz N v = 0
    simp
  simpa only [jy,Real.sin_neg,Real.cos_neg,Real.sin_pi_div_two,Real.cos_pi_div_two,
    mul_one,mul_zero,add_zero,zero_sub,neg_neg,spin,add_apply,smul_apply,ht,
    Complex.ofReal_one,Complex.ofReal_zero,zero_smul,one_smul,zero_add] using! h

theorem y_double_bound {D : ℝ} (hc : Commute H (jz N)) (hu : ‖ψ‖=1)
    (hd : ‖comm (jx N) (comm H (jx N))‖ ≤ D*N) :
    expval (comm (jy N) (comm H (jy N))) ψ ≤ D*N := by
  let w := rot (-(Real.pi/2)) ψ
  have hw : ‖w‖ = 1 := by
    have hs : ‖w‖^2 = 1 := by
      unfold w
      rw [←norm_square,rot_inner,norm_square,hu,one_pow]
    nlinarith [norm_nonneg w]
  have he : expval (comm (jx N) (comm H (jx N))) w =
      expval (comm (jy N) (comm H (jy N))) ψ := by
    simp only [expval,TowerIdentity.comm,sub_apply,ContinuousLinearMap.comp_apply,w,
      map_sub,x_quarter_turn,charge_rotation hc,inner_sub_right,rot_inner]
  rw [←he]
  refine (le_abs_self _).trans ((mean_le_norm _ hw).trans ?_)
  simpa only [hw,mul_one] using! (ContinuousLinearMap.le_opNorm _ w).trans
    (mul_le_mul_of_nonneg_right hd (norm_nonneg _))

/-- An upper limit on the applied field makes the constant independent
of the selected ground state and of the field sequence. -/
theorem AxialControl.floor {D A q : ℝ}
    (r : AxialControl H χ) (hc : Commute H (jz N))
    (g : Ground (field H (jx N) h) e ψ)
    (hn : 0 < (N:ℝ)) (hh : 0 < h) (hb : h ≤ A) (hD : 0 ≤ D)
    (hχ : 0 < χ) (hm : 0 < m)
    (hd : ‖comm (jx N) (comm H (jx N))‖ ≤ D*N)
    (hx : m*N ≤ expval (jx N) ψ) (hw : squeezeWitness ψ q) :
    m^2*ratio N (1/N) h ≤ 3*(Real.sqrt (D+1)+Real.sqrt (χ*A))*q := by
  have hA := hh.trans_le hb
  have hv : ‖jz N ψ‖^2 ≤ Real.sqrt (χ*A)*N := by
    have he := (field_noise hc (spin_frequency N) (z_symmetric N) g
      (r.susceptibility g hh.le)).2.2
    have hM := (abs_le.mp (mean_magnitude ψ g.unit)).2
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    linarith only [he,mul_le_mul_of_nonneg_left hM
      (show 0 ≤ χ*N*h by positivity),mul_le_mul_of_nonneg_left hb
      (show 0 ≤ χ*(N:ℝ)^2 by positivity),show 0 ≤ χ*A*(N:ℝ)^2 by positivity]
  have hd' : expval (comm (jy N) (comm H (jy N))) ψ ≤ D*(1/N)*(N:ℝ)^2 := by
    rw [show D*(1/N)*(N:ℝ)^2 = D*N by field_simp]
    exact y_double_bound hc g.unit hd
  exact (scaled_floor g hc hn (by positivity) hh hD hm hd' hx hv hw).2

end Squeezing.FieldGround
