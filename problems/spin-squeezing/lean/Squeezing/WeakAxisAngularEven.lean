module

public import Squeezing.WeakAxisAngularOdd
public import Squeezing.WeakAxisPairsCoercive

@[expose] public section

/-!
# Even spin transitions and the axial row error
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
local notation "rise" => ProductEnergy.raising
variable (s : Ladders N)


def amplitude (W : Mat N) := 1 + rowDefect W 0
def levelCost (W : Mat N) (j l : ℕ) :=
  amplitude W^2 * ((l:ℝ)+1) * (1 + chargeAt N j ^ 2/N) + ((l:ℝ)+1)^3/N

theorem amp_one (W : Mat N) : 1 ≤ amplitude W :=
  le_add_of_nonneg_right (defect_nn W 0)

theorem amp_pos (W : Mat N) : 0 < amplitude W := lt_of_lt_of_le zero_lt_one (amp_one W)

theorem align_small (W : Mat N) : |aligned W| ≤ amplitude W := by
  simp only [aligned,←sum_div,abs_div,abs_of_pos (show (0:ℝ)<4 by norm_num)]
  have hh := abs_sum_le_sum_abs (fun i => ∑ j, W i j) univ
  have ha : 0 ≤ ∑ i, |∑ j, W i j| := sum_nonneg fun _ _ => abs_nonneg _
  simp only [amplitude,rowDefect,imbalance,sub_zero]
  linarith only [hh,ha]

theorem central_even (hw : Regular W) (hn : 0 < N)
    (hs : 4 ≤ spin N l) (hl : l ≤ N) (h₀ : l ≤ j) (h₁ : j+1 ≤ N-l)
    (hq : |chargeAt N j| ≤ spin N l/4) (hk : k=l ∨ k+2=l) :
    spin N l^2 * ‖record s (quad W) (j+1) k l - record s (quad W) j k l‖ ≤
      1024*(1+|chargeAt N j|)*amplitude W*Real.sqrt (N*((l:ℝ)+1)) := by
  have ha := amp_one W
  have hp := amp_pos W
  rcases hk with rfl|hk
  · have he := even_diff s (quad_rank W) hn (show k+0=k by rfl) (Or.inl rfl) hs h₀ h₁ hq
    have hl' : (k:ℝ) + 1 ≤ N := by unfold spin at hs; linarith [Nat.cast_nonneg (α:=ℝ) k]
    have hx : (k:ℝ) + 1 ≤ Real.sqrt (N*((k:ℝ)+1)) := by
      rw [Real.le_sqrt (by positivity) (by positivity),sq]
      exact mul_le_mul_of_nonneg_right hl' (by positivity)
    have hk : 2*k ≤ N := by
      exact_mod_cast (show 2*(k:ℝ) ≤ N by unfold spin at hs; linarith)
    have hy := diagonal_quad s hn hw (by linarith : 1 ≤ spin N k)
      (show k ≤ N/2 by omega) (show N/2 ≤ N-k by omega)
    have ht : ‖record s (quad W) (N/2) k k‖ ≤
        20*amplitude W*Real.sqrt (N*((k:ℝ)+1)) := by
      have hu := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) k)
      linarith only [hy,align_small W,hu,ha,Nat.cast_nonneg (α:=ℝ) k,
        mul_le_mul_of_nonneg_left hx hp.le]
    linarith only [he,mul_le_mul_of_nonneg_left ht (show (0:ℝ) ≤ 48*(1+|chargeAt N j|) by positivity),
      show 0 ≤ (1+|chargeAt N j|)*amplitude W*Real.sqrt (N*((k:ℝ)+1)) by positivity]
  have he := two_diff s hw hn hk hs h₀ h₁ hq
  have hh : Real.sqrt (N*l:ℝ) ≤ Real.sqrt (N*((l:ℝ)+1)) :=
    Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α:=ℝ) N])
  refine he.trans (mul_le_mul ?_ hh (by positivity) (by positivity))
  linarith only [mul_le_mul_of_nonneg_right ha (show (0:ℝ) ≤ 1+|chargeAt N j| by positivity),
    abs_nonneg (chargeAt N j)]

theorem scale_even {S q A L X n : ℝ} (hn : 0 < n) (hn1 : 1 ≤ n) (hN : n ≤ 4*S)
    (hl : 0 ≤ L) (hx : 0 ≤ X)
    (h : S^2 * X ≤ 1024*(1+|q|)*A*Real.sqrt (n*L)) :
    (n*X)^2 ≤ 2*16384^2*(A^2*L*(1+q^2/n)) := by
  have hh : n*(n*X) ≤ 16384*(1+|q|)*A*Real.sqrt (n*L) := by
    linarith only [h,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn.le hN 2) hx]
  have hu := pow_le_pow_left₀ (by positivity) hh 2
  rw [mul_pow,mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity)] at hu
  have hv : (1+|q|)^2 ≤ 2*(n+q^2) := by
    nlinarith [sq_nonneg (1-|q|),sq_abs q,hn1]
  apply le_of_mul_le_mul_left _ (show 0 < n^2 by positivity)
  have ht := mul_le_mul_of_nonneg_right hv (show 0 ≤ (16384:ℝ)^2*A^2*(n*L) by positivity)
  field_simp at *
  linarith only [hu,ht]

theorem even_change (hw : Regular W) (hn : 16 ≤ N) (hl : 4*l ≤ N)
    (hk : k=l ∨ k+2=l) (hj : central N j) :
    ‖change s (component Z W) j k l‖^2 ≤ 2*16384^2*levelCost W j l := by
  obtain ⟨hs,hN,hq,h₀,h₁⟩ := central_range hn hl hj
  have hp : 0 < N := by omega
  have hl' : l ≤ N := by omega
  have he := scale_even (Nat.cast_pos.mpr hp) (by exact_mod_cast hp : 1 ≤ (N:ℝ)) hN
    (by positivity : 0 ≤ (l:ℝ)+1) (norm_nonneg _)
    (central_even s hw hp hs hl' h₀ h₁ hq hk)
  have ht := congrArg norm (change_tensor s hp hl' hs hq k W)
  rw [norm_smul,Complex.norm_ofNat,change,norm_smul,Complex.norm_natCast] at ht
  rw [ht,mul_pow] at he
  unfold levelCost
  linarith only [he,sq_nonneg ‖change s (component Z W) j k l‖,
    show 0 ≤ ((l:ℝ)+1)^3/N by positivity]

end Angular
end Squeezing.WeakAxis
