import Kpz.Experiment.WallDensity
import Kpz.Experiment.WallLocality

/-!
# A summable majorant for the word expansion of the product state (proof of thm:wall)

`frame_summable_majorant`: for every Hermitian nearest-neighbour bond `η` and every `R ≥ 1`,
the terms `R^{|supp w|} |Re(conj(ρ_w) A_w)|` of the word expansion of the product state, on the
time-integrated currents `A = N_t` and `A = A_Λ(t)` of every frame, have one summable majorant.
-/

noncomputable section
open Filter Set Finset Matrix Real
open scoped Topology InnerProductSpace
namespace Kpz.Experiment

open Kpz.Rows Kpz.Setting Kpz.Transport

variable {d : ℕ} [NeZero d]

private def shellRate (d : ℕ) := 2*(Fintype.card (Lt d):ℝ)^2
private theorem shellRate_one : 1 ≤ shellRate d := by
  have h : 1 ≤ (Fintype.card (Lt d):ℝ) := by exact_mod_cast Fintype.card_pos (α := Lt d)
  dsimp [shellRate]; nlinarith [sq_nonneg ((Fintype.card (Lt d):ℝ)-1)]

private theorem shell_summable : Summable (fun w : Word d => (shellRate d)⁻¹^(Setting.bd w)) := by
  classical
  let S (n : ℕ) := {w : Word d | Setting.bd w=n}
  have hinj (n : ℕ) : Function.Injective (fun w : S n => rst (-(n:ℤ)) (2*n+1) w.val) := by
    intro x y h
    apply Subtype.ext
    have hx := wd_rst (suppIn_bd x.val (le_of_eq x.prop))
    have hy := wd_rst (suppIn_bd y.val (le_of_eq y.prop))
    exact hx.symm.trans ((congrArg (wd (-(n:ℤ))) h).trans hy)
  letI (n : ℕ) : Fintype (S n) := Fintype.ofInjective _ (hinj n)
  have hD : 0 < (Fintype.card (Lt d):ℝ) := by exact_mod_cast Fintype.card_pos
  have hRate := (zero_lt_one.trans_le (shellRate_one (d:=d))).le
  apply (summable_partition (s := S) (fun w => pow_nonneg (inv_nonneg.mpr hRate) _) (fun w => ⟨Setting.bd w,rfl,fun n hn => hn.symm⟩)).mpr
  refine ⟨fun _ => (hasSum_fintype _).summable,?_⟩
  apply Summable.of_nonneg_of_le (fun n => tsum_nonneg (fun w => by positivity)) _
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).mul_left (Fintype.card (Lt d):ℝ))
  intro n
  rw [tsum_fintype]
  simp only [show ∀ w : S n, Setting.bd w.val=n from fun w => w.prop,sum_const,card_univ,nsmul_eq_mul]
  have hcard := Fintype.card_le_of_injective _ (hinj n)
  rw [Fintype.card_fun,Fintype.card_fin] at hcard
  calc (Fintype.card (S n):ℝ)*((shellRate d)⁻¹)^n ≤ (Fintype.card (Lt d):ℝ)^(2*n+1)*((shellRate d)⁻¹)^n := by
          gcongr; exact_mod_cast hcard
    _ = _ := by rw [pow_succ,pow_mul,shellRate,_root_.mul_inv_rev,mul_pow,inv_pow]; field_simp

private theorem support_card_bound (w : Word d) : w.support.card ≤ 2*Setting.bd w+1 := by
  let n := Setting.bd w
  have hsub : w.support ⊆ Finset.Icc (-(n:ℤ)) (n:ℤ) := by
    intro x hx
    have h := natAbs_le_bd hx
    rw [Finset.mem_Icc]
    dsimp [n]; omega
  have h := Finset.card_le_card hsub
  rw [Int.card_Icc] at h
  dsimp [n] at h; omega

private theorem wallWord_bound (q : Matrix (Fin d) (Fin d) ℂ) :
    ∃ V : ℝ, 1 ≤ V ∧ ∀ w : Word d, ‖wallWord q w‖ ≤ V^w.support.card := by
  let V := max 1 (∑ a : Lt d, ‖cL a q‖)
  refine ⟨V,le_max_left _ _,fun w => ?_⟩
  rw [wallWord,norm_prod,←prod_const]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro x _
  have h : ‖cL (w x) q‖ ≤ ∑ a : Lt d, ‖cL a q‖ :=
    single_le_sum (fun i _ => norm_nonneg _) (mem_univ (w x))
  have hs : ‖(wallSign x : ℂ)‖ = 1 := by unfold wallSign; split_ifs <;> norm_num
  rw [norm_mul,hs,one_mul]
  exact h.trans (le_max_right _ _)

/-- A summable majorant of the word expansion of the product state on the time-integrated
currents, uniform over all frames. -/
theorem frame_summable_majorant (η : Bond d) (q : Matrix (Fin d) (Fin d) ℂ) (t R : ℝ)
    (hR : 1 ≤ R) :
    ∃ g : Word d → ℝ, Summable g ∧ ∀ w : Word d,
      R^w.support.card*|wallAmplitude q (η.Nt q t) w| ≤ g w ∧
      ∀ b : ℤ, ∀ L : ℕ, R^w.support.card*|wallAmplitude q (η.frameTransfer q b L t) w| ≤ g w := by
  obtain ⟨V,hV,hW⟩ := wallWord_bound q
  let K := R*V
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le hR hV
  let B := shellRate d*K^2
  have hG := shellRate_one (d := d)
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le hG (one_le_pow₀ hK)
  obtain ⟨C,hC,H⟩ := frame_current_locality η q t B hB
  refine ⟨fun w => (K*C)*((shellRate d)⁻¹)^Setting.bd w,shell_summable.mul_left _,fun w => ?_⟩
  have bound (Z : Hs d) (hz : B^Setting.bd w*‖Z w‖ ≤ C) :
      R^w.support.card*|wallAmplitude q Z w| ≤ K*C*((shellRate d)⁻¹)^Setting.bd w := by
    have hh : |wallAmplitude q Z w| ≤ V^w.support.card*‖Z w‖ :=
      (Complex.abs_re_le_norm _).trans (by rw [norm_mul,Complex.norm_conj]; gcongr; exact hW _)
    have h0 := zero_lt_one.trans_le hG
    rw [inv_pow,←div_eq_mul_inv,le_div_iff₀ (pow_pos h0 _)]
    calc (R^w.support.card*|wallAmplitude q Z w|)*(shellRate d)^Setting.bd w
        ≤ ((R*V)^w.support.card*‖Z w‖)*(shellRate d)^Setting.bd w := by
            apply mul_le_mul_of_nonneg_right _ (pow_nonneg h0.le _)
            rw [mul_pow,mul_assoc]
            exact mul_le_mul_of_nonneg_left hh (pow_nonneg (zero_le_one.trans hR) _)
      _ ≤ (K^(2*Setting.bd w+1)*‖Z w‖)*(shellRate d)^Setting.bd w := by gcongr; exact support_card_bound _
      _ = K*(B^Setting.bd w*‖Z w‖) := by dsimp only [B]; rw [pow_succ,pow_mul,mul_pow]; ring
      _ ≤ K*C := mul_le_mul_of_nonneg_left hz (zero_le_one.trans hK)
  exact ⟨bound _ (H w).1,fun b L => bound _ ((H w).2 b L)⟩

end Kpz.Experiment
