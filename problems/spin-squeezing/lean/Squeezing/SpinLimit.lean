module

public import Squeezing.ChargeWave

@[expose] public section

/-!
# Necessary noise bounds on every spin readout

For a phase-modulated coherent product the axial second moment stays equal
to N/4. The uncertainty relation applied twice therefore bounds the slope
of every squeezed direction and the variance needed in its conjugate spin.
-/

noncomputable section
namespace Squeezing.SpinLimit
open ChainOperators GuardHilbert Conjecture GibbsSymmetry
open scoped InnerProductSpace

theorem uncertainty {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (A B X : V →L[ℂ] V) (ha : A.toLinearMap.IsSymmetric) (hb : B.toLinearMap.IsSymmetric)
    (c : ℝ) (h : A*B-B*A = ((c:ℂ)*Complex.I) • X) (ψ : V) :
    c^2 * (expval X ψ)^2 ≤ 4 * ‖A ψ‖^2 * ‖B ψ‖^2 := by
  have he : ((c:ℂ)*Complex.I) * ⟪ψ,X ψ⟫_ℂ =
      ⟪A ψ,B ψ⟫_ℂ - ⟪B ψ,A ψ⟫_ℂ := by
    have hf : A (B ψ)-B (A ψ) = ((c:ℂ)*Complex.I) • X ψ :=
      congrArg (fun C : V →L[ℂ] V => C ψ) h
    have ha' : ⟪A ψ,B ψ⟫_ℂ = ⟪ψ,A (B ψ)⟫_ℂ := ha _ _
    have hb' : ⟪B ψ,A ψ⟫_ℂ = ⟪ψ,B (A ψ)⟫_ℂ := hb _ _
    rw [ha',hb',←inner_sub_right,hf,inner_smul_right]
  have hu : |c| * |expval X ψ| ≤ 2*‖A ψ‖*‖B ψ‖ := calc
    _ ≤ |c| * ‖⟪ψ,X ψ⟫_ℂ‖ :=
      mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)
    _ = ‖⟪A ψ,B ψ⟫_ℂ - ⟪B ψ,A ψ⟫_ℂ‖ := by
      rw [←he,norm_mul,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,mul_one]
    _ ≤ _ := by linarith only [norm_sub_le ⟪A ψ,B ψ⟫_ℂ ⟪B ψ,A ψ⟫_ℂ,
      norm_inner_le_norm (𝕜:=ℂ) (A ψ) (B ψ),norm_inner_le_norm (𝕜:=ℂ) (B ψ) (A ψ)]
  have hh := pow_le_pow_left₀ (by positivity) hu 2
  rw [mul_pow,sq_abs,sq_abs] at hh
  linarith only [hh]

variable {N : ℕ}

theorem transverse_brackets (N : ℕ) (v w : ℝ) :
    transverse N v w * jz N - jz N * transverse N v w = ((v:ℂ)*Complex.I) • jx N ∧
    jy N * transverse N v w - transverse N v w * jy N = ((w:ℂ)*Complex.I) • jx N := by
  have hy : jy N * jz N - jz N * jy N = Complex.I • jx N :=
    (HybridCasimir.spin_algebra N).2.1
  have ht : transverse N v w = (v:ℂ) • jy N + (w:ℂ) • jz N :=
    HybridCasimir.transverse_split N v w
  have hd (a : ℝ) : (a:ℂ) • (Complex.I • jx N) = ((a:ℂ)*Complex.I) • jx N := by
    apply ContinuousLinearMap.ext; intro x
    exact smul_smul (a:ℂ) Complex.I (jx N x)
  rw [ht,←hd,←hd,←hy]
  simp only [add_mul,mul_add,mul_scalar,scalar_mul,scalar_sub]
  constructor <;> abel

theorem transverse_variance {ψ : Space N} {v w : ℝ}
    (hz : expval (transverse N v w) ψ = 0) :
    variance (transverse N v w) ψ = ‖transverse N v w ψ‖^2 := by
  have ha : (transverse N v w).toLinearMap.IsSymmetric := transverse_symmetric v w
  rw [variance,Ward.expval_square ha,hz]
  ring

theorem zero_axis (N : ℕ) (v w : ℝ) :
    ((0:ℝ):ℂ) • jx N + transverse N v w = transverse N v w := by
  have hh : ((0:ℝ):ℂ) • jx N = 0 := by
    apply ContinuousLinearMap.ext; intro ψ
    change ((0:ℝ):ℂ) • jx N ψ = (0 : Space N)
    simp
  rw [hh,zero_add]

theorem direction {ψ : Space N} (hp : ‖ψ‖=1)
    (he : ∀ v w, expval (transverse N v w) ψ = 0)
    (hz : ‖jz N ψ‖^2 = (N:ℝ)/4)
    {q : ℝ} (hw : squeezeWitness ψ q) :
    ∃ v w : ℝ, v^2+w^2=1 ∧ v^2 ≤ q ∧ N*w^2 ≤ 4*q*‖jy N ψ‖^2 ∧
      ‖transverse N v w ψ‖^2 ≤ q*N/4 := by
  have h1 : expval (jy N) ψ = 0 := he 1 0
  have h2 : expval (jz N) ψ = 0 := by rw [←PathQuench.transverse_z]; exact he 0 1
  simp only [squeezeWitness,h1,h2,zero_pow (by decide : 2≠0),add_zero,mul_zero] at hw
  obtain ⟨hx,u,v,w,hu,hperp,hh⟩ := hw
  have hxx : expval (jx N) ψ ≠ 0 := by intro h; rw [h] at hx; linarith
  have hu0 := (mul_eq_zero.mp hperp).resolve_right hxx
  subst u
  rw [zero_axis,transverse_variance (he v w)] at hh
  have hm : (expval (jx N) ψ)^2 ≤ ((N:ℝ)/2)^2 := by
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_expval_le _ ψ hp).trans (jx_norm N)) 2
  have hn : 0 < (N:ℝ) := by
    by_contra! hn
    have hh' : (N:ℝ)=0 := le_antisymm hn (Nat.cast_nonneg _)
    rw [hh'] at hm; linarith
  have ha : (transverse N v w).toLinearMap.IsSymmetric := transverse_symmetric v w
  have hb : (jz N).toLinearMap.IsSymmetric := by
    rw [←PathQuench.transverse_z]; exact transverse_symmetric 0 1
  have hy : (jy N).toLinearMap.IsSymmetric := transverse_symmetric 1 0
  obtain ⟨hv,hw⟩ := transverse_brackets N v w
  have hr := uncertainty _ _ _ ha hb v hv ψ
  rw [hz] at hr
  have hq : v^2 ≤ q := (mul_le_mul_iff_of_pos_right hx).mp (by linarith only [hr,hh])
  have hq0 : 0 ≤ q := (sq_nonneg _).trans hq
  refine ⟨v,w,by linarith only [hu],hq,?_,?_⟩
  · apply (mul_le_mul_iff_of_pos_right hx).mp
    linarith only [mul_le_mul_of_nonneg_left (uncertainty _ _ _ hy ha w hw ψ) hn.le,
      mul_le_mul_of_nonneg_left hh (sq_nonneg ‖jy N ψ‖)]
  · apply (mul_le_mul_iff_of_pos_left hn).mp
    linarith only [hh,mul_le_mul_of_nonneg_left hm hq0]

theorem axis {u : ℝ → ℂ} (hu : ∀ m, ‖u m‖ = 1) (he : ∀ m, u (-m) = u m)
    {q : ℝ} (hw : squeezeWitness (ChargeWave.state N u) q) :
    ∃ v w : ℝ, v^2+w^2=1 ∧ v^2 ≤ q ∧ N*w^2 ≤ 4*q*‖jy N (ChargeWave.state N u)‖^2 ∧
      ‖transverse N v w (ChargeWave.state N u)‖^2 ≤ q*N/4 :=
  direction (ChargeWave.unit N hu) (ChargeWave.even_mean he N) (ChargeWave.z_norm N hu) hw

end Squeezing.SpinLimit
