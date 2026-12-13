module

public import Squeezing.FieldGroundRing
public import Squeezing.QuarticThermalEnergy

@[expose] public section

/-!
# Ground states of a charge potential in a transverse field

The Hamiltonian F(Q) − hX has a ground vector with amplitudes depending
only on charge. Taking coordinatewise absolute values first gives
nonzero overlap with the aligned product. A finite spectral filter then
isolates its ground component within the space of charge amplitudes.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity ChainOperators Exchange Conjecture SpinBath ChargeWave Axial
open scoped InnerProductSpace

variable {N : ℕ} {H : Op N} {F : ℝ → ℝ} {h E : ℝ} {ψ : Space N}

/-- The action of the transverse magnetization on functions of the charge. -/
def xAction (N : ℕ) (u : ℝ → ℂ) (m : ℝ) : ℂ :=
  (N:ℂ)/4*(u (m-1)+u (m+1)) + (m:ℂ)/2*(u (m-1)-u (m+1))

theorem x_state (N : ℕ) (u : ℝ → ℂ) :
    jx N (state N u) = state N (xAction N u) := by
  apply PiLp.ext
  intro x
  let m := bathCharge x / 2
  let L := u (m-1)
  let R := u (m+1)
  have hs (i : Fin N) :
      sx i (state N u) x = ((L+R)/4 + z x i*((L-R)/2))*plusX N x := by
    change 1/2 * state N u (flip i x) = _
    rw [apply_state u (flip i x),spin_flip,show plusX N (flip i x)=plusX N x from rfl]
    cases h : x i <;> simp [z,h,L,R,m] <;> ring
  have hc (f : Fin N → Space N) : (∑ i, f i) x = ∑ i, f i x :=
    map_sum (PiLp.projₗ (𝕜:=ℂ) 2 (fun _ : Config N => ℂ) x) f Finset.univ
  simp only [jx,sum_apply,hc,hs,←Finset.sum_mul,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,ChainPhase.z_sum,
    apply_state,xAction,L,R,m]
  push_cast
  ring

theorem filter_state (F : ℝ → ℝ) (h r : ℝ) (u : ℝ → ℂ) :
    ∃ w, state N w = field (profile N F) (jx N) h (state N u) - (r:ℂ) • state N u := by
  refine ⟨fun m => (F m:ℂ)*u m - (h:ℂ)*xAction N u m - (r:ℂ)*u m,?_⟩
  rw [field,sub_apply,smul_apply,x_state]
  apply PiLp.ext
  intro x
  simp only [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,profile_apply,apply_state]
  ring

/-- A common eigenvector condition on one product implies the same
eigenvalue on every charge-dependent amplitude. -/
theorem aligned_state_eigen (hc : Commute H (jz N))
    (he : H (plusX N) = (E:ℂ) • plusX N) (u : ℝ → ℂ) :
    H (state N u) = (E:ℂ) • state N u := by
  have hs (f : ℝ → ℝ) :
      H (profile N f (plusX N)) = (E:ℂ) • profile N f (plusX N) := by
    have h : H (profile N f (plusX N)) = profile N f (H (plusX N)) :=
      congrArg (fun A : Op N => A (plusX N)) (Rotational.commute_profile hc f).eq
    rw [h,he,map_smul]
  have hw : state N u = profile N (fun m => (u m).re) (plusX N) +
      Complex.I • profile N (fun m => (u m).im) (plusX N) := by
    apply PiLp.ext
    intro x
    simp only [apply_state,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,profile_apply]
    rw [←mul_assoc,←add_mul,mul_comm Complex.I,Complex.re_add_im]
  rw [hw,map_add,map_smul,hs,hs,smul_add,smul_comm Complex.I]

def modulus (v : Space N) : Space N := WithLp.toLp 2 (fun x => (‖v x‖:ℂ))

theorem modulus_sq (v : Space N) (x : Config N) : ‖modulus v x‖^2 = ‖v x‖^2 := by
  change ‖(‖v x‖:ℂ)‖^2 = _
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem modulus_profile (F : ℝ → ℝ) (v : Space N) :
    expval (profile N F) (modulus v) = expval (profile N F) v := by
  simp only [QuarticThermal.profile_form,modulus_sq]

theorem modulus_x (v : Space N) : expval (jx N) v ≤ expval (jx N) (modulus v) := by
  simp only [expval,jx,sum_apply,inner_sum,PiLp.inner_apply,Complex.re_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ => ?_
  change (⟪v x,(1/2:ℂ) * v (flip i x)⟫_ℂ).re ≤
    (⟪(‖v x‖:ℂ),(1/2:ℂ) * (‖v (flip i x)‖:ℂ)⟫_ℂ).re
  refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [norm_mul,RCLike.inner_apply,Complex.conj_ofReal]
  norm_num
  exact le_of_eq (by ring)

theorem modulus_overlap (hu : ‖ψ‖ = 1) : inner ℂ (modulus ψ) (plusX N) ≠ 0 := by
  have hx : ∃ x, ψ x ≠ 0 := by
    by_contra! h
    have hz : ψ = 0 := PiLp.ext (fun x => h x)
    rw [hz,norm_zero] at hu
    exact zero_ne_one hu
  have hp (x : Config N) : (inner ℂ (modulus ψ x) (plusX N x)).re =
      (Real.sqrt (Fintype.card (Config N):ℝ))⁻¹ * ‖ψ x‖ := by
    change (inner ℂ (‖ψ x‖:ℂ) (((Real.sqrt (Fintype.card (Config N):ℝ))⁻¹:ℝ):ℂ)).re = _
    rw [RCLike.inner_apply,Complex.conj_ofReal,Complex.re_ofReal_mul,Complex.ofReal_re]
  have ht : 0 < (inner ℂ (modulus ψ) (plusX N)).re := by
    rw [PiLp.inner_apply,Complex.re_sum]
    simp only [hp]
    obtain ⟨x,hx⟩ := hx
    have hn : 0 < ‖ψ x‖ := norm_pos_iff.mpr hx
    have hc : 0 < (Fintype.card (Config N):ℝ) := by exact_mod_cast Fintype.card_pos
    exact Finset.sum_pos' (fun y _ => by positivity) ⟨x,Finset.mem_univ _,by positivity⟩
  exact fun he => by rw [he,Complex.zero_re] at ht; exact lt_irrefl _ ht

theorem overlapping_ground (hh : 0 ≤ h)
    (g : Ground (field (profile N F) (jx N) h) E ψ) :
    ∃ v, Ground (field (profile N F) (jx N) h) E v ∧ inner ℂ v (plusX N) ≠ 0 := by
  have hu : ‖modulus ψ‖ = 1 := by
    have h₁ : ‖modulus ψ‖^2 = ‖ψ‖^2 := by simp only [EuclideanSpace.norm_sq_eq,modulus_sq]
    rw [g.unit] at h₁
    nlinarith [norm_nonneg (modulus ψ)]
  refine ⟨modulus ψ,ground_of_minimum g.symmetric g.minimum hu ?_,modulus_overlap g.unit⟩
  have hl := g.minimum (modulus ψ)
  rw [hu,one_pow,mul_one] at hl
  refine le_antisymm ?_ hl
  rw [←g.mean,field_form,field_form,modulus_profile]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (modulus_x ψ) hh) _

/-- Extract an eigenvector using only differences H − r on an invariant
class of amplitudes. The eigenvalue is detected by a single overlap. -/
theorem spectral_filter (hs : H.toLinearMap.IsSymmetric)
    (he : H ψ = (E:ℂ) • ψ) (hover : inner ℂ ψ (plusX N) ≠ 0)
    (hinv : ∀ r : ℝ, ∀ u, ∃ w, state N w = H (state N u) - (r:ℂ) • state N u) :
    ∃ u, state N u ≠ 0 ∧ H (state N u) = (E:ℂ) • state N u := by
  classical
  have hn : Module.finrank ℂ (Space N) = 2^N :=
    by simp [Space,finrank_euclideanSpace,Config]
  obtain ⟨B,D,_,_,hD,_,_⟩ := triple_basis hn H H H hs hs hs
    (Commute.refl _) (Commute.refl _) (Commute.refl _)
  have hi {x : Space N} {d : ℝ} (hx : H x = (d:ℂ) • x) (z : Space N) :
      inner ℂ x (H z) = (d:ℂ)*inner ℂ x z := by
    have h : inner ℂ (H x) z = inner ℂ x (H z) := hs x z
    rw [←h,hx,inner_smul_left,Complex.conj_ofReal]
  have hw (s : Finset (Fin (2^N))) :
      ∃ u, inner ℂ ψ (state N u) ≠ 0 ∧
        ∀ i ∈ s, D i ≠ E → inner ℂ (B i) (state N u) = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      have h : state N (fun _ => 1) = plusX N := PiLp.ext fun x => one_mul _
      exact ⟨fun _ => 1,by rw [h]; exact hover,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨u,hu,hw⟩ := ih
      by_cases hd : D i = E
      · refine ⟨u,hu,?_⟩
        intro j hj hjd
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact (hjd hd).elim
        exact hw j hj hjd
      obtain ⟨w,hf⟩ := hinv (D i) u
      refine ⟨w,?_,?_⟩
      · rw [hf,inner_sub_right,hi he,inner_smul_right,←sub_mul]
        exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast Ne.symm hd)) hu
      intro j hj hjd
      rw [hf,inner_sub_right,hi (hD j),inner_smul_right]
      rcases Finset.mem_insert.mp hj with rfl|hj
      · rw [sub_self]
      rw [hw j hj hjd,mul_zero,mul_zero,sub_self]
  obtain ⟨u,hu,hw⟩ := hw Finset.univ
  refine ⟨u,fun hz => hu (by rw [hz,inner_zero_right]),?_⟩
  apply B.repr.injective
  apply PiLp.ext
  intro i
  rw [B.repr_apply_apply,B.repr_apply_apply,hi (hD i),inner_smul_right]
  by_cases hd : D i = E
  · rw [hd]
  rw [hw i (Finset.mem_univ _) hd,mul_zero,mul_zero]

theorem profile_ground_state (hh : 0 ≤ h)
    (g : Ground (field (profile N F) (jx N) h) E ψ) :
    ∃ u, state N u ≠ 0 ∧
      field (profile N F) (jx N) h (state N u) = (E:ℂ) • state N u := by
  obtain ⟨v,hv,hover⟩ := overlapping_ground hh g
  exact spectral_filter hv.symmetric hv.eigen hover (filter_state F h)

end Squeezing.FieldGround
