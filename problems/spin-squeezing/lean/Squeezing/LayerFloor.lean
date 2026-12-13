module

public import Squeezing.LayerMoments

@[expose] public section

/-!
# An all-time floor from the hidden fraction

At every twisting angle the contribution of the global covariance
is nonnegative. The unrecovered part of the independent-site noise
therefore gives a floor $M/(N+M-1)$ for every measured readout.
With equal layer sizes this exceeds one half at every finite size.
-/

noncomputable section
namespace Squeezing.Layer

open ChainOperators Conjecture Exchange Mixed

variable {n M : ℕ} {p x q b : ℝ} {K : Op (n+2)}

theorem form_nonnegative (n : ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1) (x u v : ℝ) :
    0 ≤ form n p x u v := by
  have hh := MixedNoise.pure_floor n (pow_le_one₀ hp hp') x
  have hd := (sq_nonneg _).trans hh
  unfold determinant at hd
  unfold form
  linear_combination u^2*hd + sq_nonneg (Mixed.shear n p x*u+v)

theorem polarization_bound (n : ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1) (x : ℝ) :
    polarization n p x ^ 2 ≤ 1 := by
  have hh : |polarization n p x| ≤ 1 := by
    rw [polarization,abs_mul,abs_pow,abs_of_nonneg hp]
    exact (mul_le_of_le_one_right hp
      (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _))).trans hp'
  simpa only [sq_abs] using pow_le_one₀ (abs_nonneg _) hh (n:=2)

theorem observed_floor (hp : 0 ≤ p) (hp' : p ≤ 1) (hw : Witness (observed n M p x) q) :
    loss n M ≤ q * polarization (n+M) p x ^ 2 ∧ loss n M ≤ q := by
  obtain ⟨hP,u,v,_,he⟩ := (witness_iff hp hp').mp hw
  have hf : loss n M ≤ q*polarization (n+M) p x ^ 2 := le_trans (le_add_of_nonneg_right
    (mul_nonneg (retained_positive n M).le (form_nonnegative _ hp hp' x u v))) he
  have hq := nonneg_of_mul_nonneg_left ((loss_nonnegative n M).trans hf)
    (sq_pos_of_ne_zero hP)
  exact ⟨hf,hf.trans (mul_le_of_le_one_right hq (polarization_bound _ hp hp' x))⟩

theorem all_time (hK : Rotational K) (V : Config M → ℝ) (t : ℝ)
    (hw : Witness (reduced M (bad K M b + hidden V) t) q) :
    (M:ℝ)/((n:ℝ)+M+1) ≤ q := by
  rw [bad_reduced hK] at hw
  exact (observed_floor zero_le_one le_rfl hw).2

theorem equal_layers (hK : Rotational K) (V : Config (n+2) → ℝ) (t : ℝ)
    (hw : Witness (reduced (n+2) (bad K (n+2) b + hidden V) t) q) :
    1/2 < q := by
  apply lt_of_lt_of_le _ (all_time hK V t hw)
  rw [lt_div_iff₀ (by positivity)]
  push_cast
  linarith

theorem observe (hp : 0 ≤ p) (hp' : p ≤ 1) (hP : 0 < polarization (n+M) p x)
    (hw : Witness (state (n+M+2) p x) q) :
    Witness (observed n M p x)
      (loss n M / polarization (n+M) p x ^ 2 + retained n M*q) := by
  obtain ⟨u,v,hu,hq⟩ := ((signs (n+M+2) hp hp').witness_iff hP).mp hw
  rw [witness_iff hp hp']
  refine ⟨hP.ne',u,v,hu,?_⟩
  rw [add_mul,div_mul_cancel₀ _ (by positivity),mul_assoc]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hq (retained_positive n M).le) _

theorem extend (hp : 0 ≤ p) (hp' : p ≤ 1) (hP : 0 < polarization (n+M) p x)
    (hw : Witness (observed n M p x) q) :
    Witness (state (n+M+2) p x)
      ((q - loss n M / polarization (n+M) p x ^ 2)/retained n M) := by
  obtain ⟨_,u,v,hu,hq⟩ := (witness_iff hp hp').mp hw
  rw [state,(signs (n+M+2) hp hp').witness_iff hP]
  refine ⟨u,v,hu,?_⟩
  change form (n+M) p x u v ≤ _
  rw [div_mul_eq_mul_div,le_div_iff₀ (retained_positive _ _),sub_mul,
    div_mul_cancel₀ _ (by positivity)]
  linarith only [hq]

theorem cost_eq (hp : 0 ≤ p) (hp' : p ≤ 1) (hP : 0 < polarization (n+M) p x) :
    cost (observed n M p x) = loss n M / polarization (n+M) p x ^ 2 +
      retained n M*cost (state (n+M+2) p x) := by
  have h := signs (n+M+2) hp hp'
  have ht : Witness (state (n+M+2) p x) (upper (n+M) p x) := h.trial hP
  have hl : BddBelow {q | Witness (state (n+M+2) p x) q} :=
    ⟨_,fun _ hq => h.obstruction hP hq⟩
  have hm : BddBelow {q | Witness (observed n M p x) q} :=
    ⟨_,fun _ hq => (observed_floor hp hp' hq).2⟩
  have hr := retained_positive n M
  apply le_antisymm
  · rw [←sub_le_iff_le_add',mul_comm (retained n M),←div_le_iff₀ hr]
    apply le_csInf ⟨_,ht⟩
    intro q hq
    rw [div_le_iff₀ hr,sub_le_iff_le_add',mul_comm q]
    exact csInf_le hm (observe hp hp' hP hq)
  · apply le_csInf ⟨_,observe hp hp' hP ht⟩
    intro q hq
    have he := (le_div_iff₀ hr).mp (csInf_le hl (extend hp hp' hP hq))
    unfold cost
    linarith only [he]

end Squeezing.Layer
