module

public import Squeezing.GraphSpinAngleLadder

@[expose] public section

/-!
# The charge recurrence for matrix blocks of an actual spin tensor
-/

noncomputable section
namespace Squeezing.GraphSpin.Angle
variable {S q a b : ℝ} {d i j k l N : ℕ}

open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture
  GraphEnergy GraphEnergy.Sharp SpinTraces OAT Mixed
open Complex (I)
open scoped InnerProductSpace
variable {H T L R : Op N} {A B : Single} {W : Mat N}

open ProductEnergy (raising)
open GibbsSymmetry
open GraphEnergy.Gaussian.Balance (site_next site_injective)
open GraphEnergy.Gaussian.Balance.Packet (C C_star C_idem C_charge P_star P_C D edge Ladders)
local notation "chargeAt" => GraphEnergy.Gaussian.Balance.site
variable (s : Ladders N)

variable {l' : ℕ}

theorem left_multiply {A L L' : Op N} (h : star A*L = (a:ℂ) • L') :
    star L*A = (a:ℂ) • star L' := by
  simpa only [star_mul,star_star,star_smul,Complex.star_def,Complex.conj_ofReal] using
    congrArg star h

theorem between {A L L' B R R' : Op N} (T : Op N)
    (h : star A*L = (a:ℂ) • L') (g : B*R = (b:ℂ) • R') :
    star L*(A*T*B)*R = ((a*b:ℝ):ℂ) • (star L'*T*R') := by
  rw [←mul_assoc,←mul_assoc,left_multiply h,scalar_mul,scalar_mul,scalar_mul,mul_assoc _ B R,g,
    mul_scalar,smul_smul,Complex.ofReal_mul]

theorem star_total (N : ℕ) : star (casimir N) = casimir N :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (casimir_hermitian N)

theorem star_charge (N : ℕ) : star (jz N) = jz N :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (GraphCost.axial_symmetric N)

theorem RankTwo.equal (h : RankTwo T) (hn : 0 < N) (hl : l ≤ N) (hr : l' ≤ N) (j : ℕ) :
    let S := spin N l
    let R := spin N l'
    let q := chargeAt N (j+1)
    ((R*(R+1)+S*(S+1)-2*q^2-6:ℝ):ℂ) • record s T (j+1) l' l =
      ((step S q*step R q:ℝ):ℂ) • record s T (j+2) l' l +
      ((step S (q-1)*step R (q-1):ℝ):ℂ) • record s T j l' l := by
  dsimp only
  unfold RankTwo at h
  have ht := congrArg (fun A => star (mapTo s (j+1) l') * A * mapTo s (j+1) l) h
  have hu := between T (show star (star (raising N))*mapTo s (j+1) l' = _ by
      rw [star_star]; exact raise_map s hn (j+1) hr) (raise_map s hn (j+1) hl)
  have hd := between T (lower_map s hn j hr) (lower_map s hn j hl)
  have hq := between T (show star (jz N)*mapTo s (j+1) l' = _ by
      rw [star_charge]; exact charge_map s (j+1) l') (charge_map s (j+1) l)
  have he := left_multiply (show star (casimir N)*mapTo s (j+1) l' = _ by
      rw [star_total]; exact length_map s (j+1) l')
  simp only [mul_add,add_mul,mul_scalar,scalar_mul,hu,hd,hq] at ht
  rw [←mul_assoc _ (casimir N) T,he,scalar_mul,scalar_mul,
    mul_assoc _ (T*casimir N),mul_assoc T (casimir N),length_map,mul_scalar,mul_scalar] at ht
  rw [show chargeAt N (j+1)-1=chargeAt N j by rw [site_next,add_sub_cancel_right]]
  unfold record
  simp only [value,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_pow,
    Complex.ofReal_one,Complex.ofReal_ofNat,mul_assoc] at ht ⊢
  linear_combination (norm := module) ht

end Squeezing.GraphSpin.Angle
