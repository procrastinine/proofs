module

public import Squeezing.FieldGroundWell

@[expose] public section

/-!
# Sharp lower field threshold for an axial potential

For even size a central state has charge zero. Acting with X creates
only the two neighboring charges and their energy cost is controlled
by a+c. At odd size there are two adjacent central charges of equal
energy. Their superposition gives a uniform contrast in arbitrarily
small positive fields.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity ChainOperators Exchange Conjecture SpinBath ChargeTorque Axial
open scoped InnerProductSpace

variable {N : ℕ} {H K : Op N} {h e E a c b L q : ℝ} {ψ v : Space N}

theorem WellComparison.central_ground (w : WellComparison H K a c L)
    (g : Ground K E v) (hz : jz N v = (q:ℂ) • v) (hq : |q| ≤ 1/2) :
    Ground H (E+polynomial a c q) v := by
  refine ground_of_minimum w.hermitian ?_ g.unit ?_
  · intro x
    have h₁ := central_minimum hz g.unit hq x
    have h₂ := central_minimum hz g.unit hq (jz N x)
    have h₃ := (mul_le_mul_of_nonneg_left h₁ (sq_nonneg q)).trans h₂
    unfold polynomial
    linarith only [w.lower x,g.minimum x,mul_le_mul_of_nonneg_left h₁ w.quadratic,
      mul_le_mul_of_nonneg_left h₃ w.quartic]
  rw [w.central q v hz hq,g.mean,g.unit,one_pow,mul_one]

theorem neutral_large_spin (ho : CentralOrder K L) (hn : 0 < (N:ℝ)) (hN : Even N) :
    ∃ E v, Ground K E v ∧ jz N v = ((0:ℝ):ℂ) • v ∧ N/(4*L) ≤ ‖jx N v‖ := by
  obtain ⟨E,q,v,g,hz,hq,hx⟩ := ho hn
  have hp := central_parity hz g.unit hq
  rw [parityCost,ite_eq_left hN] at hp
  have h₀ : q = 0 := by nlinarith
  exact ⟨E,v,g,by rw [hz,h₀],hx⟩

theorem WellComparison.neutral_ground (w : WellComparison H K a c L)
    (g : Ground K E v) (hz : jz N v = ((0:ℝ):ℂ) • v) : Ground H E v := by
  simpa [polynomial] using! w.central_ground g hz (by norm_num)

theorem neutral_charge_fourth (hz : jz N v = ((0:ℝ):ℂ) • v) (hu : ‖v‖ = 1)
    (x : Space N) : ‖jz N x‖^2 ≤ ‖jz N (jz N x)‖^2 := by
  obtain ⟨y,hy⟩ := actual_charge hz hu
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun z' _ => ?_
  obtain ⟨n,hn⟩ := charge_difference z' y
  rw [hy,sub_zero] at hn
  change ‖(∑ i,z z' i)*x z'‖^2 ≤ ‖(∑ i,z z' i)*((∑ i,z z' i)*x z')‖^2
  rw [ChainPhase.z_sum,←Complex.ofReal_ofNat,←Complex.ofReal_div,hn,norm_mul,norm_mul,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,mul_pow,mul_pow,sq_abs]
  rcases eq_or_ne n 0 with h|h
  · simp [h]
  have h' : 1 ≤ (n:ℝ)^2 := by
    rcases lt_or_gt_of_ne h with h'|h'
    · have : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      nlinarith
    have : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    nlinarith
  exact le_mul_of_one_le_left (by positivity) h'

theorem WellComparison.even_threshold (w : WellComparison H K a c L) (hN : Even N)
    (g : Ground (field H (jx N) h) e ψ) (hn : 0 < (N:ℝ)) (hh : 0 ≤ h) :
    (a+c)*expval (jx N) ψ ≤ h*(N:ℝ)^2 := by
  obtain ⟨E,v,hv,hz,_⟩ := neutral_large_spin w.ordered hn hN
  have hx : expval (jx N) v = 0 := congrArg Complex.re
    (charge_orthogonal hz (Commute.one_left _))
  have ht := g.minimum v
  rw [hv.unit,one_pow,mul_one,field_form,(w.neutral_ground hv hz).mean,hx] at ht
  have he := g.mean
  rw [field_form] at he
  have hb := hv.minimum ψ
  rw [g.unit,one_pow,mul_one] at hb
  apply contrast_from_charge g.unit w.positive hh
  linarith only [he,ht,hb,w.lower ψ,mul_le_mul_of_nonneg_left
    (neutral_charge_fourth hz hv.unit ψ) w.quartic]

theorem neutral_neighbors (hz : jz N v = ((0:ℝ):ℂ) • v) :
    jz N (jz N (jx N v)) = jx N v ∧ ‖jz N (jx N v)‖^2 = ‖jx N v‖^2 := by
  have h₀ := congrArg (fun B : Op N => B v) (spin_frequency N)
  simp only [TowerIdentity.comm,sub_apply,ContinuousLinearMap.comp_apply,hz,Complex.ofReal_zero,
    zero_smul,map_zero,sub_zero] at h₀
  refine ⟨h₀,?_⟩
  rw [←z_square]
  change (inner ℂ (jx N v) (jz N (jz N (jx N v)))).re = _
  rw [h₀,norm_square]

theorem WellComparison.neutral_gain (w : WellComparison H K a c L)
    (g : Ground (field H (jx N) h) e ψ)
    (hv : Ground K E v) (hz : jz N v = ((0:ℝ):ℂ) • v) (s : ℝ) :
    2*h*s*‖jx N v‖^2 ≤ h*expval (jx N) ψ*(1+s^2*‖jx N v‖^2) +
      s^2*L*(a+c)*‖jx N v‖^2 := by
  have g₀ := w.neutral_ground hv hz
  obtain ⟨h₁,h₂⟩ := neutral_neighbors hz
  have hc := w.upper (jx N v)
  have hk : K (jx N v) = jx N (K v) := congrArg (fun A : Op N => A v) w.invariant.x.eq
  have hkv : expval K (jx N v) = E*‖jx N v‖^2 := by
    rw [expval,hk,hv.eigen,map_smul,inner_smul_right,Complex.re_ofReal_mul,norm_square]
  rw [h₁,h₂,hkv] at hc
  have ho : inner ℂ v (jx N v) = 0 := charge_orthogonal hz (Commute.one_left _)
  have ho' : inner ℂ (jx N v) v = 0 := by rw [←inner_conj_symm,ho,map_zero]
  have hx : expval (jx N) v = 0 := congrArg Complex.re ho
  have ht := g.minimum (trial v (jx N v) s)
  rw [trial_norm,hv.unit,ho,Complex.zero_re,field_form,trial_form w.hermitian,
    trial_form (x_symmetric N),g₀.mean,g₀.eigen,inner_smul_right,ho',mul_zero (E:ℂ),
    Complex.zero_re,hx,norm_square,charge_cubic hz] at ht
  have hE := g₀.minimum ψ
  rw [g.unit,one_pow,mul_one] at hE
  have he := g.mean
  rw [field_form] at he
  have hs : E-e ≤ h*expval (jx N) ψ := by linarith only [hE,he]
  linarith only [ht,mul_le_mul_of_nonneg_left hc (sq_nonneg s),
    mul_le_mul_of_nonneg_right hs (show 0 ≤ 1+s^2*‖jx N v‖^2 by positivity)]

theorem WellComparison.even_magnet (w : WellComparison H K a c L) (hN : Even N)
    (g : Ground (field H (jx N) h) e ψ)
    (hn : 0 < (N:ℝ)) (hh : 0 < h) (hb : 0 < b) (hl : b*L*(a+c) ≤ h*N) :
    fraction ((1/(4*L))^2) b*N ≤ expval (jx N) ψ := by
  obtain ⟨E,v,hv,hz,hx⟩ := neutral_large_spin w.ordered hn hN
  have ht := w.neutral_gain g hv hz (b/N)
  have hL := zero_lt_one.trans_le w.factor
  let X := ‖jx N v‖^2
  let s := b/(N:ℝ)
  let r := (1/(4*L))^2
  have hr : 0 < r := by unfold r; positivity
  have hX : r*(N:ℝ)^2 ≤ X := by
    unfold r X
    rw [←mul_pow,one_div,inv_mul_eq_div]
    exact pow_le_pow_left₀ (by positivity) hx 2
  have hs : 0 < s := by unfold s; positivity
  have hk : s*L*(a+c) ≤ h := by unfold s; field_simp; linarith only [hl]
  have hmain : s*X ≤ expval (jx N) ψ * (1+s^2*X) := by
    apply (mul_le_mul_iff_of_pos_left hh).mp
    unfold s X at *
    linarith only [ht,mul_le_mul_of_nonneg_right hk
      (mul_nonneg hs.le (sq_nonneg ‖jx N v‖))]
  have hX' : 0 < X := lt_of_lt_of_le (by positivity) hX
  apply le_trans _ ((div_le_iff₀ (by positivity : 0 < 1+s^2*X)).2 hmain)
  change fraction r b * N ≤ _
  rw [fraction,div_mul_eq_mul_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  unfold s
  field_simp
  linarith only [hX]

theorem WellComparison.odd_magnet (w : WellComparison H K a c L) (hN : Odd N)
    (g : Ground (field H (jx N) h) e ψ) (hn : 0 < (N:ℝ)) (hh : 0 < h) :
    N/(8*L) ≤ expval (jx N) ψ := by
  obtain ⟨E,q,v,hv,hz,hq,hx⟩ := w.ordered hn
  obtain ⟨u,hku,hu,hu₁,hu₂⟩ := doublet w.invariant hN hv hz hq
  have hp : 0 < ‖u‖ := by nlinarith [norm_nonneg u, sq_nonneg ‖jx N v‖]
  have hq' := odd_charge hN hz hv.unit hq
  have ho := eigen_orthogonal (z_symmetric N) hz hu
    (show q ≠ -q by rcases hq' with h|h <;> linarith)
  have h₀ : expval (jx N) v = 0 := congrArg Complex.re
    (charge_orthogonal hz (Commute.one_left _))
  have h₁ : expval (jx N) u = 0 := congrArg Complex.re
    (charge_orthogonal hu (Commute.one_left _))
  let t := trial v u (1/‖u‖)
  have ht : ‖t‖^2 = 2 := by
    unfold t
    rw [trial_norm,hv.unit,ho,Complex.zero_re]
    field_simp
    ring
  have htx : expval (jx N) t = ‖u‖ := by
    unfold t
    rw [trial_form (x_symmetric N),h₀,h₁]
    field_simp
    linarith only [congrArg (‖u‖*·) hu₂]
  have g₀ := w.central_ground hv hz hq
  have hu' : expval H u = (E+polynomial a c q)*‖u‖^2 := by
    rw [w.central (-q) u hu (by rwa [abs_neg]),expval,hku,inner_smul_right,
      Complex.re_ofReal_mul,norm_square,polynomial,polynomial]
    ring
  have het : expval H t = (E+polynomial a c q)*2 := by
    have ho' : inner ℂ u v = 0 := by rw [←inner_conj_symm,ho,map_zero]
    unfold t
    rw [trial_form w.hermitian,g₀.mean,g₀.eigen,inner_smul_right,ho',mul_zero,
      Complex.zero_re,hu']
    field_simp
    ring
  have hmin := g₀.minimum ψ
  rw [g.unit,one_pow,mul_one] at hmin
  have he := g.mean
  rw [field_form] at he
  have htest := g.minimum t
  rw [ht,field_form,het,htx] at htest
  have hxr : N/(4*L) ≤ ‖u‖ := hx.trans (by nlinarith [norm_nonneg ‖jx N v‖,sq_nonneg ‖jx N v‖])
  rw [show (N:ℝ)/(8*L) = N/(4*L)/2 by ring]
  apply (mul_le_mul_iff_of_pos_left hh).mp
  linarith only [he,hmin,htest,mul_le_mul_of_nonneg_left hxr hh.le]

theorem WellComparison.magnet (w : WellComparison H K a c L)
    (g : Ground (field H (jx N) h) e ψ)
    (hn : 0 < (N:ℝ)) (hh : 0 < h) (hb : 0 < b) (hl : Odd N ∨ b*L*(a+c) ≤ h*N) :
    min (1/(8*L)) (fraction ((1/(4*L))^2) b)*N ≤ expval (jx N) ψ := by
  rcases Nat.even_or_odd N with hn'|hn'
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hn.le).trans
      (w.even_magnet hn' g hn hh hb (hl.resolve_left (Nat.not_odd_iff_even.mpr hn')))
  · have hm := w.odd_magnet hn' g hn hh
    apply (mul_le_mul_of_nonneg_right (min_le_left _ _) hn.le).trans
    rw [one_div,inv_mul_eq_div]
    exact hm

end Squeezing.FieldGround
