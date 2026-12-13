module

public import Squeezing.ProductEnergyTrajectory

@[expose] public section

/-!
# Comparing a charged observable with a rotating reference

Suppose the reference equation for $A$ is $[K,A]=AD$ with a
conserved Hermitian frequency operator $D$. In the actual equation
$[H,A]=AD+L$, assume $L^*L$ also commutes with $D$. Multiplying on
the right by the phase for the remaining time then preserves the
root mean square of the error. The resulting estimate uses the
instantaneous torque in the actual mixed state.
-/

noncomputable section
namespace Squeezing.ProductEnergy

open ChainOperators Conjecture GuardHilbert TowerIdentity Mixed Ward Velocity GibbsSymmetry
open Complex (I)

variable {N : ℕ} {σ H D A L K U : Op N} {s t C : ℝ}

def columns (V : Op N) : Op N →L[ℂ] PiLp 2 (fun _ : Exchange.Config N => Space N) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => hsColumns (EuclideanSpace.basisFun _ ℂ) (A*V)
      map_add' := by intro A B; rw [add_mul]; rfl
      map_smul' := by intro z A; rw [scalar_mul]; rfl }

theorem rms_path (h : 0 ≤ σ) {f g : ℝ → Op N} (hd : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x ∈ Set.uIcc s t, rms σ (g x) ≤ C) :
    rms σ (f t-f s) ≤ C*|t-s| := by
  obtain ⟨V,_,hv⟩ := prepared_factor h
  let T := (columns V).restrictScalars ℝ
  have he (A : Op N) : rms σ A = ‖T A‖ := by
    rw [rms,hv,hs_columns (EuclideanSpace.basisFun (Exchange.Config N) ℂ)]
    rfl
  have hf (x : ℝ) : HasDerivAt (T ∘ f) (T (g x)) x :=
    T.hasFDerivAt.comp_hasDerivAt x (hd x)
  have hb (x) (hx : x ∈ Set.uIcc s t) : ‖T (g x)‖ ≤ C := (he _).symm.le.trans (hg x hx)
  have ht := (convex_uIcc (𝕜:=ℝ) s t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hf x).hasDerivWithinAt) hb Set.left_mem_uIcc Set.right_mem_uIcc
  rw [he,map_sub,←Real.norm_eq_abs]
  exact ht

theorem rms_right (hu : U ∈ unitary (Op N)) (hc : Commute U (star A*A)) (σ : Op N) :
    rms σ (A*U) = rms σ A := by
  unfold rms Ward.prepared
  rw [star_mul,←mul_assoc,mul_assoc (star U),mul_assoc (star U),hc.symm.eq,
    ←mul_assoc,(Unitary.mem_iff.mp hu).1,one_mul]

theorem phase_derivative (D : Op N) (r t : ℝ) :
    HasDerivAt (fun x => propagator D (x-t)) ((-I • D)*propagator D (r-t)) r := by
  have he (u : ℝ) : propagator D u = NormedSpace.exp (u • (-I • D)) := by
    rw [propagator,←smul_assoc,Complex.real_smul,mul_comm (u:ℂ)]
  have h := (hasDerivAt_exp_smul_const' (-I • D) (r-t)).scomp r
    ((hasDerivAt_id' r).sub_const t)
  rw [one_smul] at h
  simp only [he]
  exact h

def rotating (H D A : Op N) (t x : ℝ) := translate H A x * propagator D (x-t)

theorem rotating_at (hH : H.toLinearMap.IsSymmetric) (hc : Commute H D)
    (ha : comm H A = A*D + L) (t x : ℝ) :
    HasDerivAt (rotating H D A t) (I • (translate H L x * propagator D (x-t))) x := by
  have hd := (derivative_at hH A x).mul (phase_derivative D x t)
  have hu : translate H (A*D + L) x = translate H A x * D + translate H L x := by
    rw [show translate H (A*D + L) x = translate H (A*D) x + translate H L x by
      rw [translate,mul_add,add_mul,translate,translate],translate_mul hH,translate_unchanged hH hc]
  rw [ha,translate_smul,hu] at hd
  convert! hd using 1
  rw [scalar_mul,scalar_mul,mul_scalar,add_mul,mul_assoc,smul_add,
    neg_smul I (translate H A x*(D*propagator D (x-t)))]
  abel

theorem rotating_end (H D A : Op N) (t : ℝ) : rotating H D A t t = translate H A t := by
  have hu : propagator D 0 = 1 := by
    rw [propagator,Complex.ofReal_zero,mul_zero]
    exact expo_zero D
  rw [rotating,sub_self,hu,mul_one]

theorem rotating_start (hK : K.toLinearMap.IsSymmetric) (hc : Commute K D)
    (ha : comm K A = A*D) (H : Op N) (t : ℝ) : rotating H D A t 0 = translate K A t := by
  have hd (x : ℝ) : HasDerivAt (rotating K D A t) 0 x := by
    have hv := rotating_at (L:=0) hK hc (by rw [ha,add_zero]) t x
    simpa only [translate,mul_zero,zero_mul,smul_zero] using hv
  have he := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv) 0 t
  rw [rotating_end,rotating,translate_zero] at he
  rw [rotating,translate_zero]
  exact he

theorem translate_preserves (hH : H.toLinearMap.IsSymmetric) (hc : Commute H D)
    (ha : Commute D A) (t : ℝ) : Commute D (translate H A t) := by
  have he := congrArg (fun T => translate H T t) ha.eq
  simp only [translate_mul hH,translate_unchanged hH hc] at he
  exact he

theorem compare_action (hσ : 0 ≤ σ) (hH : H.toLinearMap.IsSymmetric)
    (hK : K.toLinearMap.IsSymmetric) (hD : D.toLinearMap.IsSymmetric)
    (hc : Commute H D) (hk : Commute K D)
    (ha : comm H A = A*D + L) (hi : comm K A = A*D)
    (hl : Commute D (star L*L))
    (ht : ∀ x, rms σ (translate H L x) ≤ C) (t : ℝ) :
    rms σ (translate H A t-translate K A t) ≤ C*|t| := by
  rw [←rotating_end H D A t,←rotating_start hK hk hi H t]
  conv_rhs => rw [←sub_zero t]
  apply rms_path hσ (rotating_at hH hc ha _)
  intro x _
  have hh := translate_preserves hH hc hl x
  rw [translate_mul hH,translate_star] at hh
  rw [rms,prepared_smul hσ,Complex.norm_I,one_mul]
  change rms σ _ ≤ C
  rw [rms_right (propagator_unitary hD _) (propagator_commutes hh _)]
  exact ht x

end Squeezing.ProductEnergy
