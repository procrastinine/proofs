module

public import Kpz.Profile.WavePainleveEvolutionFamily
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Joint smoothness through zero tilt

The signed quadratic forms give a first-order system in two variables.
Its coefficients are smooth because the scalar solution is positive
and the sum of the squares never vanishes. This gives all orders of
differentiability, including at the symmetry point.
-/

@[expose] public section

noncomputable section

open Real Filter
open scoped Topology ContDiff

namespace Kpz.Profile.Painleve.Evolution

private lemma smooth_step {n : ℕ} {f d : ℝ → ℝ}
    (h : ∀ s, HasDerivAt f (d s) s) (hd : ContDiff ℝ n d) :
    ContDiff ℝ (↑(n+1:ℕ)) f := by
  rw [Nat.cast_add,Nat.cast_one,contDiff_succ_iff_deriv]
  exact ⟨fun s => (h s).differentiableAt,by simp,
    by rw [show deriv f = d from funext (fun s => (h s).deriv)]; exact hd⟩

private lemma two_step {n : ℕ} {f d e : ℝ → ℝ → ℝ}
    (h₁ : ∀ u v, HasDerivAt (fun z => f z v) (d u v) u)
    (h₂ : ∀ u v, HasDerivAt (f u) (e u v) v)
    (hd : ContDiff ℝ n (Function.uncurry d)) (he : ContDiff ℝ n (Function.uncurry e)) :
    ContDiff ℝ (↑(n+1:ℕ)) (Function.uncurry f) := by
  let L (z : ℝ) := ContinuousLinearMap.toSpanSingleton ℝ z
  have hL : Continuous L := by
    have h : L = (fun z : ℝ => z • ContinuousLinearMap.id ℝ ℝ) := by
      funext z
      apply ContinuousLinearMap.ext
      intro t
      simp [L,mul_comm]
    rw [h]
    fun_prop
  have h (w : ℝ × ℝ) : HasFDerivAt (Function.uncurry f)
      ((L (d w.1 w.2)).coprod (L (e w.1 w.2))) w :=
    (hasStrictFDerivAt_uncurry_coprod
      (f₁:=fun u v => L (d u v)) (f₂:=fun u v => L (e u v))
      (.of_forall (fun z => (h₁ z.1 z.2).hasFDerivAt))
      (.of_forall (fun z => (h₂ z.1 z.2).hasFDerivAt))
      (hL.comp hd.continuous).continuousAt
      (hL.comp he.continuous).continuousAt).hasFDerivAt
  rw [Nat.cast_add,Nat.cast_one,contDiff_succ_iff_fderiv]
  refine ⟨fun w => (h w).differentiableAt,by simp,?_⟩
  have hF : fderiv ℝ (Function.uncurry f) =
      (fun w : ℝ × ℝ => d w.1 w.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        e w.1 w.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
    funext w
    rw [(h w).fderiv]
    apply ContinuousLinearMap.ext
    intro t
    simp [L,mul_comm]
  rw [hF]
  exact (hd.smul_const _).add (he.smul_const _)

variable (T : Tilt)

lemma scalar_smooth : ContDiff ℝ ∞ T.q ∧ ContDiff ℝ ∞ T.v := by
  suffices ∀ n : ℕ, ContDiff ℝ n T.q ∧ ContDiff ℝ n T.v from
    ⟨contDiff_infty.mpr (fun n => (this n).1),contDiff_infty.mpr (fun n => (this n).2)⟩
  intro n
  induction n with
  | zero =>
    simp only [Nat.cast_zero,contDiff_zero,continuous_iff_continuousAt]
    exact ⟨fun z => (T.scalar.first z).continuousAt,fun z => (T.scalar.second z).continuousAt⟩
  | succ n ih =>
    refine ⟨smooth_step T.scalar.first ih.2,smooth_step
      (d:=fun z => z*T.q z + 2*T.q z^3) T.scalar.second ?_⟩
    exact (contDiff_id.mul ih.1).add (contDiff_const.mul (ih.1.pow 3))

theorem weight_smooth {H F : ℝ → ℝ} (hw : Weight T.q 1 H F) :
    ContDiff ℝ ∞ H ∧ ContDiff ℝ ∞ F := by
  have hq := (scalar_smooth T).1
  suffices ∀ n : ℕ, ContDiff ℝ n H ∧ ContDiff ℝ n F from
    ⟨contDiff_infty.mpr (fun n => (this n).1),contDiff_infty.mpr (fun n => (this n).2)⟩
  intro n
  induction n with
  | zero =>
    simp only [Nat.cast_zero,contDiff_zero,continuous_iff_continuousAt]
    exact ⟨fun z => (hw.first z).continuousAt,fun z => (hw.second z).continuousAt⟩
  | succ n ih =>
    refine ⟨smooth_step (d:=fun z => -1*T.q z^2) hw.first ?_,
      smooth_step (d:=fun z => H z*F z) hw.second (ih.1.mul ih.2)⟩
    exact contDiff_const.mul (((contDiff_infty.mp hq) n).pow 2)

private lemma recover_forms {n : ℕ}
    (hP : ContDiff ℝ n (fun w : ℝ × ℝ => T.P |w.1| w.2))
    (hR : ContDiff ℝ n (Function.uncurry (R T))) :
    ContDiff ℝ n (Function.uncurry (D T)) ∧
    ContDiff ℝ n (fun w : ℝ × ℝ => T.p |w.1| w.2) := by
  have hq : ContDiff ℝ n (fun w : ℝ × ℝ => T.q w.2) :=
    ((contDiff_infty.mp (scalar_smooth T).1) n).comp contDiff_snd
  have hD : ContDiff ℝ n (Function.uncurry (D T)) := by
    have he : Function.uncurry (D T) =
        Function.uncurry (R T) / (fun w : ℝ × ℝ => T.q w.2) := by
      funext w
      exact (mul_div_cancel_left₀ _ (T.scalar.positive _).ne').symm
    rw [he]
    exact hR.div hq fun w => (T.scalar.positive w.2).ne'
  have he : (fun w : ℝ × ℝ => T.p |w.1| w.2) =
      fun w : ℝ × ℝ => T.q w.2 * √((D T w.1 w.2)^2 + 4*(T.P |w.1| w.2)^2) := by
    funext w
    rw [show (D T w.1 w.2)^2 + 4*(T.P |w.1| w.2)^2 = C T w.1 w.2 ^ 2
      by linear_combination -product_difference T w.1 w.2,
      sqrt_sq (show 0 ≤ C T w.1 w.2 by unfold C; positivity)]
    rfl
  rw [he]
  refine ⟨hD,hq.mul (((hD.pow 2).add (contDiff_const.mul (hP.pow 2))).sqrt ?_)⟩
  intro w
  change D T w.1 w.2 ^ 2 + 4*(T.P |w.1| w.2)^2 ≠ 0
  have hp : 0 < T.P |w.1| w.2 := (T.pair (abs_nonneg w.1)).product_pos T.scalar _
  positivity

theorem pair_smooth :
    ContDiff ℝ ∞ (fun w : ℝ × ℝ => T.P |w.1| w.2) ∧
    ContDiff ℝ ∞ (Function.uncurry (R T)) := by
  suffices ∀ n : ℕ, ContDiff ℝ n (fun w : ℝ × ℝ => T.P |w.1| w.2) ∧
      ContDiff ℝ n (Function.uncurry (R T)) from
    ⟨contDiff_infty.mpr (fun n => (this n).1),contDiff_infty.mpr (fun n => (this n).2)⟩
  intro n
  induction n with
  | zero =>
    simp only [Nat.cast_zero,contDiff_zero]
    exact ⟨P_joint T,((scalar_smooth T).1.continuous.comp continuous_snd).mul (D_joint T)⟩
  | succ n ih =>
    have hq := ((contDiff_infty.mp (scalar_smooth T).1) n).comp
      (contDiff_snd (E:=ℝ))
    have hv := ((contDiff_infty.mp (scalar_smooth T).2) n).comp
      (contDiff_snd (E:=ℝ))
    have ⟨hD,hp⟩ := recover_forms T ih.1 ih.2
    have h₁ := hv.mul hD
    have h₂ := contDiff_fst.mul hp
    refine ⟨two_step (f:=fun u => T.P |u|)
      (d:=fun u v => T.v v*D T u v-u*T.p |u| v) (e:=fun u => T.p |u|)
      (tilt_P T) (edge_P T) (h₁.sub h₂) hp,?_⟩
    exact two_step (d:=fun u v => (v-u^2+2*T.q v^2)*T.p |u| v -
      4*T.q v*T.v v*T.P |u| v)
      (e:=fun u v => T.v v*D T u v+u*T.p |u| v) (tilt_R T) (edge_R T)
      ((((contDiff_snd.sub (contDiff_fst.pow 2)).add
        (contDiff_const.mul (hq.pow 2))).mul hp).sub
        (((contDiff_const.mul hq).mul hv).mul ih.1)) (h₁.add h₂)

theorem density_smooth : ContDiff ℝ ∞ (fun w : ℝ × ℝ => T.p |w.1| w.2) := by
  obtain ⟨hP,hR⟩ := pair_smooth T
  exact contDiff_infty.mpr fun n =>
    (recover_forms T (contDiff_infty.mp hP n) (contDiff_infty.mp hR n)).2

theorem primitive_smooth :
    ContDiff ℝ ∞ (fun w : ℝ × ℝ => T.G |w.1| w.2) := by
  obtain ⟨hP,hR⟩ := pair_smooth T
  rw [contDiff_infty]
  intro n
  have h : ContDiff ℝ (↑(n+1:ℕ)) (fun w : ℝ × ℝ => T.G |w.1| w.2) := by
    have h₁ := (contDiff_infty.mp hP) n
    have h₂ := (contDiff_infty.mp hR) n
    exact two_step (f:=fun u => T.G |u|)
      (d:=fun u v => R T u v-2*u*T.P |u| v) (e:=fun u => T.P |u|)
      (tilt_G T) (edge_G T)
      (h₂.sub ((contDiff_const.mul contDiff_fst).mul h₁)) h₁
  exact h.of_le (Nat.cast_le.mpr n.le_succ)

end Kpz.Profile.Painleve.Evolution
