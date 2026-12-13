module

public import Squeezing.VelocityPointerInitial
public import Squeezing.FieldGroundLimit

@[expose] public section

/-!
# Two-sided transverse noise before the quench

The conjugate of a unit transverse readout with coefficients (u,v,w)
can be chosen with coefficients (0,−w,v). Its commutator has expectation
equal to the longitudinal mean times i, even when the measured ensemble
has a small tilt. Thus the measured ensemble has no scalable squeezing
before it evolves.
-/

noncomputable section
namespace Squeezing.Velocity.Pointer
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum.Radius
open scoped InnerProductSpace

open RotationSpectrum Filter MixedNoise FieldRotation
open scoped Topology

variable {N : ℕ} {σ : Op N} {a K u v w : ℝ}

theorem axis_bounds (hu : u^2+v^2+w^2=1) : |v| ≤ 1 ∧ |w| ≤ 1 := by
  constructor <;> nlinarith [sq_nonneg u,sq_nonneg v,sq_nonneg w,sq_abs v,sq_abs w]

theorem yz_bound (h : 0 ≤ σ)
    (hk : Ward.prepared σ (jy N) + Ward.prepared σ (jz N) ≤ K * Real.sqrt N)
    (hv : |v| ≤ 1) (hw : |w| ≤ 1) :
    Ward.prepared σ (transverse N v w) ≤ K * Real.sqrt N := by
  rw [HybridCasimir.transverse_split]
  refine (Ward.prepared_add h).trans (le_trans ?_ hk)
  rw [prepared_smul h,prepared_smul h,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs]
  exact add_le_add (mul_le_of_le_one_left Ward.prepared_nonneg hv)
    (mul_le_of_le_one_left Ward.prepared_nonneg hw)

theorem tilted_upper (hn : 0 < N) (h : 0 ≤ σ) (ht : basisTrace σ = 1)
    (ha : 0 < a) (hm : a*N ≤ mean σ (jx N))
    (hk : Ward.prepared σ (jy N) + Ward.prepared σ (jz N) ≤ K * Real.sqrt N)
    (hu : u^2+v^2+w^2=1)
    (hp : u*mean σ (jx N)+v*mean σ (jy N)+w*mean σ (jz N)=0) :
    Ward.prepared σ (spin u v w) ≤ (1+1/(2*a))*K*Real.sqrt N := by
  have hN := volume_pos hn
  have hx : 0 < mean σ (jx N) := (mul_pos ha hN).trans_le hm
  obtain ⟨hv,hw⟩ := axis_bounds hu
  have hy := yz_bound h hk hv hw
  have he : |u| * (a*N) ≤ K * Real.sqrt N := by
    refine (mul_le_mul_of_nonneg_left hm (abs_nonneg _)).trans ?_
    have hh : u*mean σ (jx N) = -mean σ (transverse N v w) := by
      rw [transverse_mean]; linarith only [hp]
    rw [←abs_of_pos hx,←abs_mul,hh,abs_neg]
    exact (prepared_mean h ht).trans hy
  have hi : |u| * (N/2) ≤ 1/(2*a)*(K*Real.sqrt N) := by
    field_simp
    linarith only [he]
  rw [spin]
  refine (Ward.prepared_add h).trans ?_
  rw [prepared_smul h,Complex.norm_real,Real.norm_eq_abs]
  refine (add_le_add ((mul_le_mul_of_nonneg_left
    ((prepared_le_norm h ht).trans (jx_norm N)) (abs_nonneg u)).trans hi) hy).trans_eq ?_
  ring

theorem conjugate_mean (hu : u^2+v^2+w^2=1)
    (hp : u*mean σ (jx N)+v*mean σ (jy N)+w*mean σ (jz N)=0) :
    mean σ (spin (v*v-w*(-w)) (w*0-u*v) (u*(-w)-v*0)) = mean σ (jx N) := by
  rw [mean_spin,transverse_mean]
  linear_combination mean σ (jx N)*hu - u*hp

theorem transverse_floor (h : 0 ≤ σ)
    (hu : u^2+v^2+w^2=1)
    (hp : u*mean σ (jx N)+v*mean σ (jy N)+w*mean σ (jz N)=0)
    (p : ℝ) :
    p*mean σ (jx N) - p^2*Ward.prepared σ (transverse N (-w) v)^2 ≤
      noise σ (spin u v w) := by
  have he := FieldGround.spin_bracket N u v w 0 (-w) v
  dsimp only at he
  rw [one_mul,spin_plane] at he
  have hc := shifted_positive h (FieldGround.spin_symmetric N u v w)
    (transverse_symmetric _ _) he p
  rw [conjugate_mean hu hp] at hc
  have hb : star (transverse N (-w) v) = transverse N (-w) v :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (transverse_symmetric _ _)
  have hh : mean σ (spin u v w) = 0 := by
    rw [mean_spin,transverse_mean]
    linarith only [hp]
  rw [prepared_sq h,hb,←sq,noise,hh,zero_pow (by decide : 2 ≠ 0),sub_zero]
  linarith only [hc]

def floorRate (a K : ℝ) := a^2/(4*K^2)
def upperRate (a K : ℝ) := ((1+1/(2*a))*K)^2

theorem transverse_bounds (hn : 0 < N) (h : 0 ≤ σ) (ht : basisTrace σ = 1)
    (ha : 0 < a) (hm : a*N ≤ mean σ (jx N)) (hK : 0 < K)
    (hk : Ward.prepared σ (jy N) + Ward.prepared σ (jz N) ≤ K * Real.sqrt N)
    (hu : u^2+v^2+w^2=1)
    (hp : u*mean σ (jx N)+v*mean σ (jy N)+w*mean σ (jz N)=0) :
    floorRate a K * N ≤ noise σ (spin u v w) ∧
      noise σ (spin u v w) ≤ upperRate a K * N := by
  obtain ⟨hv,hw⟩ := axis_bounds hu
  constructor
  · have hh := yz_bound h hk (show |-w| ≤ 1 by rwa [abs_neg]) hv
    have hj := pow_le_pow_left₀ Ward.prepared_nonneg hh 2
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at hj
    let p := a/(2*K^2)
    refine le_trans ?_ (transverse_floor h hu hp p)
    refine le_trans ?_ (sub_le_sub (mul_le_mul_of_nonneg_left hm (show 0 ≤ p by
      unfold p; positivity)) (mul_le_mul_of_nonneg_left hj (sq_nonneg _)))
    unfold p floorRate
    exact le_of_eq (by field_simp; ring)
  have hs : star (spin (N:=N) u v w) = spin u v w :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (FieldGround.spin_symmetric _ _ _ _)
  have hh := pow_le_pow_left₀ Ward.prepared_nonneg (tilted_upper hn h ht ha hm hk hu hp) 2
  rw [prepared_sq h,hs,←sq,mul_pow _ (Real.sqrt (N:ℝ)),Real.sq_sqrt (Nat.cast_nonneg _)] at hh
  exact (sub_le_self _ (sq_nonneg _)).trans hh

theorem mean_cap (h : 0 ≤ σ) (ht : basisTrace σ = 1) :
    mean σ (jx N)^2 + mean σ (jy N)^2 + mean σ (jz N)^2 ≤ (N:ℝ)^2 := by
  have hn (A : Op N) (ha : ‖A‖ ≤ N/2) : mean σ A^2 ≤ ((N:ℝ)/2)^2 := by
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((prepared_mean h ht).trans
      ((prepared_le_norm h ht).trans ha)) 2
  have hz : ‖jz N‖ ≤ N/2 := by
    rw [←PathQuench.transverse_z]
    exact transverse_norm N 0 1 (by norm_num)
  linarith only [hn _ (jx_norm N),hn (jy N) (transverse_norm N 1 0 (by norm_num)),
    hn _ hz,sq_nonneg (N:ℝ)]

theorem witness_floor (hn : 0 < N) (h : 0 ≤ σ) (ht : basisTrace σ = 1)
    (ha : 0 < a) (hm : a*N ≤ mean σ (jx N)) (hK : 0 < K)
    (hk : Ward.prepared σ (jy N) + Ward.prepared σ (jz N) ≤ K * Real.sqrt N)
    {q : ℝ} (hw : Witness σ q) : floorRate a K ≤ q := by
  obtain ⟨h₁,u,v,w,hu,hp,hq⟩ := hw
  have hb := (transverse_bounds hn h ht ha hm hK hk hu hp).1
  have hN := volume_pos hn
  have hc := mul_le_mul_of_nonneg_left hb hN.le
  have h₀ : 0 < floorRate a K := by unfold floorRate; positivity
  have hq' : 0 < q :=
    pos_of_mul_pos_left (lt_of_lt_of_le (mul_pos hN (mul_pos h₀ hN)) (hc.trans hq)) h₁.le
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hN)
  refine le_trans ?_ ((hc.trans hq).trans (mul_le_mul_of_nonneg_left (mean_cap h ht) hq'.le))
  exact le_of_eq (by ring)

variable {β χ m : ℝ} {s : Spin.System β χ m}

theorem initial_signal (h : s.Order) : ∀ᶠ n in atTop,
    m/2*(s.f.sites n:ℝ) ≤ mean (oriented s n) (jx (s.f.sites n)) := by
  have he : Tendsto (fun n => 0 / Real.sqrt (s.f.sites n)) atTop (𝓝 0) := by
    simp only [zero_div]
    exact tendsto_const_nhds
  have hh := contrast (t:=fun _ => 0) h he
  filter_upwards [hh.eventually_const_lt (half_lt_self s.signal)] with n hn
  rw [output,after_mean,translate_zero] at hn
  exact ((lt_div_iff₀ (s.volume n)).mp hn).le

theorem initial_bounds (h : s.Order) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n in atTop,
      (∀ q, Witness (oriented s n) q → c ≤ q) ∧
      ∀ u v w : ℝ, u^2+v^2+w^2=1 →
        u*mean (oriented s n) (jx (s.f.sites n)) + v*mean (oriented s n) (jy (s.f.sites n)) +
          w*mean (oriented s n) (jz (s.f.sites n)) = 0 →
        c*(s.f.sites n) ≤ noise (oriented s n) (spin u v w) ∧
          noise (oriented s n) (spin u v w) ≤ C*(s.f.sites n) := by
  have hm := half_pos s.signal
  have hk : 0 < initialBound β χ := by unfold initialBound; positivity
  refine ⟨floorRate (m/2) (initialBound β χ),upperRate (m/2) (initialBound β χ),
    by unfold floorRate; positivity,by unfold upperRate; positivity,?_⟩
  filter_upwards [initial_signal h,initial_noise h] with n hs hn
  exact ⟨fun _ => witness_floor (s.sites n) (oriented_positive s n) (oriented_trace s n)
    hm hs hk hn, fun _ _ _ => transverse_bounds (s.sites n) (oriented_positive s n)
      (oriented_trace s n) hm hs hk hn⟩

end Squeezing.Velocity.Pointer
