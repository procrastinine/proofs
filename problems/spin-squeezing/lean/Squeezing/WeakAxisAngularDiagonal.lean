module

public import Squeezing.WeakAxisAngularRecord

@[expose] public section

/-!
# Compressing the axial energy to one total spin
-/

noncomputable section
namespace Squeezing.WeakAxis
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture GraphEnergy Mixed QuarticThermal
open scoped ComplexConjugate InnerProductSpace
open Complex (I)
variable {N : ℕ} {g c h t a : ℝ} {v w : Space N}

namespace Angular
open Pairs GraphSpin GraphSpin.Angle GraphEnergy.Sharp
open GibbsSymmetry (mul_scalar scalar_mul)
open GraphEnergy.Gaussian.Balance (site_next site_injective)
open GraphEnergy.Gaussian.Balance.Packet
  (C C_commute C_star C_idem C_charge P_star P_C Ladders ladders)
local notation "chargeAt" => GraphEnergy.Gaussian.Balance.site
variable {W : Mat N} {i j k l r : ℕ} {H T K : Op N} {q : ℝ}


open RotationSpectrum.Magnet (star_norm)
variable (s : Ladders N)

theorem diagonal_quad (hn : 0 < N) (hw : Regular W) (hs : 1 ≤ spin N l)
    (hj : l ≤ j) (hi : j ≤ N-l) :
    ‖record s (quad W) j l l‖ ≤ 2*(8*l+2*|aligned W|) := by
  have hl : l ≤ N := by omega
  have hq : |chargeAt N j| ≤ spin N l := by
    have ha : (l:ℝ) ≤ j := by exact_mod_cast hj
    have hb : (j:ℝ)+l ≤ N := by exact_mod_cast (show j+l≤N by omega)
    unfold GraphEnergy.Gaussian.Balance.site spin
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hz : |shape 0 (spin N l) (chargeAt N j)| ≤ 2*|shape 0 (spin N l) (spin N l)| := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) hq 2
    rw [sq_abs] at hh
    have hp : 0 ≤ (3 * spin N l^2 - spin N l*(spin N l+1)) := by nlinarith
    rw [shape,shape,abs_of_nonneg hp,abs_le]
    constructor <;> nlinarith [sq_nonneg (chargeAt N j)]
  obtain ⟨A,hA⟩ := (quad_rank W).evaluate s hn (k:=l) (l:=l) (d:=0) rfl (by norm_num) hs
  have hb := quad_top_norm s hn hl hw
  rw [hA _ (by omega) le_rfl,top_coord hl,norm_smul,Real.norm_eq_abs] at hb
  rw [hA j hj hi,norm_smul,Real.norm_eq_abs]
  linarith only [hb,mul_le_mul_of_nonneg_right hz (norm_nonneg A)]

theorem diagonal_valid (hn : 0 < N) (hw : Regular W) (hs : 1 ≤ spin N l)
    (hj : l ≤ j) (hi : j ≤ N-l) :
    ‖record s (component Z W) j l l‖ ≤ 6*l+2*|aligned W| := by
  have hh := norm_sub_norm_le ( (3:ℂ) • record s (component Z W) j l l )
    (record s (V W W W) j l l)
  rw [←record_traceless,norm_smul,Complex.norm_ofNat,
    all_rotational s (DiffuseSpin.isotropic W) hn hj hi] at hh
  linarith only [hh,diagonal_quad s hn hw hs hj hi,iso_top_norm s hn (by omega : l ≤ N) hw,
    abs_nonneg (aligned W)]

theorem outside (h : j < l ∨ N-l < j) : mapTo s j l = 0 := by
  refine s.absent j l ?_
  rw [spin,GraphEnergy.Gaussian.Balance.site]
  rcases h with h|h
  · have hh : (j:ℝ) < l := by exact_mod_cast h
    linarith [neg_le_abs ((j:ℝ)-N/2)]
  have hh : (N:ℝ) < j+l := by exact_mod_cast (show N < j+l by omega)
  linarith [le_abs_self ((j:ℝ)-N/2)]

theorem diagonal_all (hn : 0 < N) (hw : Regular W) (hs : 1 ≤ spin N l) (j : ℕ) :
    ‖record s (component Z W) j l l‖ ≤ 6*l+2*|aligned W| := by
  by_cases hx : j < l ∨ N-l < j
  · rw [record,outside s hx,mul_zero,norm_zero]
    positivity
  exact diagonal_valid s hn hw hs (by omega) (by omega)

theorem from_record (T : Op N) (j l : ℕ) (v : Space N)
    (hv : P N l v = v) :
    expval T (C N j v) = expval (record s T j l l) (star (s.U j) v) := by
  rw [record_form,mapTo,mul_apply_eq_comp,←mul_apply_eq_comp (P N l),
    (P_starU s j l).eq,mul_apply_eq_comp,hv,←mul_apply_eq_comp,s.onto]

theorem charge_form (h : Commute (jz N) T) (v : Space N) :
    ∑ j ∈ range (N+1), expval T (C N j v) = expval T v := by
  have he (j : ℕ) : expval T (C N j v) = (⟪C N j v,T v⟫_ℂ).re := by
    have hi : (C N j).toLinearMap.IsSymmetric :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (C_star N j)
    unfold expval
    rw [←mul_apply_eq_comp,←(C_commute j h).eq,mul_apply_eq_comp,←hi.apply_clm,
      ←mul_apply_eq_comp,C_idem]
  simp_rw [he]
  rw [←Complex.re_sum,←sum_inner,charge_sum,expval]

theorem norm_source (j : ℕ) (v : Space N) : ‖star (s.U j) v‖ ≤ ‖C N j v‖ := by
  have hh := (star (s.U j)).le_opNorm (C N j v)
  rw [←mul_apply_eq_comp,s.target_star,star_norm] at hh
  exact hh.trans (mul_le_of_le_one_left (norm_nonneg _) (s.U_norm _))

theorem norm_eval (T : Op N) (v : Space N) : |expval T v| ≤ ‖T‖ * ‖v‖^2 := by
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm v (T v)).trans ?_)
  exact (mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)).trans_eq (by ring)

theorem axial_cap (hw : Regular W) (v : Space N) :
    |expval (component Z W) v| ≤ N/4*‖v‖^2 := by
  rw [Pairs.row_sum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => row_cap hw v i).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem compress (hn : 0 < N) (hw : Regular W) (hv : P N l v = v) :
    |expval (component Z W) v| ≤ (6*l+2*|aligned W|+1)*‖v‖^2 := by
  let s := ladders hn
  by_cases hs : 1 ≤ spin N l
  · rw [←charge_form (axial_charge W),←charge_parseval v,mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro j _
    rw [from_record s _ j l v hv]
    exact (norm_eval _ _).trans (mul_le_mul
      ((diagonal_all s hn hw hs j).trans (le_add_of_nonneg_right zero_le_one))
      (pow_le_pow_left₀ (norm_nonneg _) (norm_source s j v) 2)
      (sq_nonneg _) (by positivity))
  refine (axial_cap hw v).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  unfold spin at hs
  linarith [abs_nonneg (aligned W),Nat.cast_nonneg (α:=ℝ) l]

theorem diagonal {γ : ℝ} (hn : 0 < N) (hw : Regular W) (hγ : |γ| ≤ 1)
    (l : ℕ) (v : Space N) (hv : P N l v = v) :
    expval (component Z W) v ≤
      (16 + rowDefect W γ)*(((l:ℝ)+1)*‖v‖^2 + ‖jz N v‖^2/N) := by
  have hh := compress hn (centered_regular hw hγ) hv
  have hq : star (jz N) = jz N :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (GraphCost.axial_symmetric N)
  have hp : expval (jz N^2) v = ‖jz N v‖^2 := by rw [sq,←square_form hq]
  have ha := aligned_centered hn hγ (W:=W)
  have hd : 0 ≤ rowDefect W γ := sum_nonneg fun _ _ => abs_nonneg _
  rw [centered_energy hn W γ,eval_sub,form_add,show (2:ℂ)=((2:ℝ):ℂ) by norm_num,
    expval_rsmul,expval_rsmul,expval_rsmul,eval_one,hp]
  rw [div_mul_eq_mul_div,mul_div_assoc]
  obtain ⟨hl,hu⟩ := abs_le.mp hγ
  linarith only [sq_nonneg ‖v‖,(abs_le.mp hh).2,mul_le_mul_of_nonneg_right ha (sq_nonneg ‖v‖),
    mul_le_mul_of_nonneg_right hl (sq_nonneg ‖v‖),
    mul_le_mul_of_nonneg_right hu (show 0 ≤ ‖jz N v‖^2/N by positivity),
    show 0 ≤ (4*(l:ℝ)+13+rowDefect W γ/2+rowDefect W γ*l)*‖v‖^2 by positivity,
    show 0 ≤ (15+rowDefect W γ)*(‖jz N v‖^2/N) by positivity]

end Angular
end Squeezing.WeakAxis
