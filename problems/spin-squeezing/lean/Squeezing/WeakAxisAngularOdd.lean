module

public import Squeezing.WeakAxisAngularTwice
public import Squeezing.GraphSpinAngleVelocity

@[expose] public section

/-!
# The odd change of total spin at two neighboring charges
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


def change (s : Ladders N) (T : Op N) (j k l : ℕ) :=
  (N:ℂ) • (record s T (j+1) k l - record s T j k l)

def odd (W : Mat N) := (2:ℂ) • removeZ W - extra W 0

theorem change_adjoint (ht : star T = T) (j k l : ℕ) :
    star (change s T j k l) = change s T j l k := by
  have hh := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp ht
  rw [change,star_smul _ (record s T (j+1) k l - record s T j k l),
    star_natCast,RotationSpectrum.Radius.star_minus,swap_record s hh,swap_record s hh,change]

theorem change_tensor (hn : 0 < N) (hl : l ≤ N) (hs : 4 ≤ spin N l)
    (hq : |chargeAt N j| ≤ spin N l/4) (k : ℕ) (W : Mat N) :
    change s (quad W) j k l = (3:ℂ) • change s (component Z W) j k l := by
  rw [change,change,record_traceless,record_traceless,
    rotational_diff s (DiffuseSpin.isotropic W) hn hl hs hq]
  module

theorem odd_top (hw : Regular W) (hW : W.IsSymm) (hn : 0 < N) (hk : k+1=l)
    (hl : l ≤ N) :
    (step (spin N l+1) (spin N l):ℂ) • record s (quad W) (N-l) k l =
      (3:ℂ) • peak s (odd W) k l := by
  rw [←peak_record s _ hn hk hl,raise_quad,rise_current hw hW 0,
    Complex.ofReal_zero,zero_smul ℂ (rise N),sub_zero,mul_scalar,scalar_mul,odd,peak,
    show N-k=N-l+1 by omega]

theorem odd_coefficient {S q : ℝ} (hs : 4 ≤ S) (hq : |q| ≤ S/4) (hN : N ≤ 4*S) :
    ∃ c : ℝ, |c| ≤ 16 ∧
      N*(shape 1 S (q+1)-shape 1 S q) = c*(step (S+1) S*shape 1 S S) := by
  have hp := top_intensity hs
  have hn : 0 < step (S+1) S * shape 1 S S := by nlinarith
  refine ⟨_,?_,(div_mul_cancel₀ (N*(shape 1 S (q+1)-shape 1 S q)) hn.ne').symm⟩
  rw [abs_div,abs_of_pos hn,abs_mul,Nat.abs_cast,div_le_iff₀ hn]
  linarith only [hp,mul_le_mul hN (one_step hs hq) (abs_nonneg _) (by linarith : 0 ≤ 4*S)]

theorem odd_change (hw : Regular W) (hW : W.IsSymm) (hn : 16 ≤ N) (hl : 4*l ≤ N)
    (hk : k+1=l) (hj : central N j) :
    ∃ c : ℝ, |c| ≤ 16 ∧ change s (component Z W) j k l =
      (c:ℂ) • peak s (odd W) k l := by
  obtain ⟨hs,hN,hq,h₀,h₁⟩ := central_range hn hl hj
  have hp : 0 < N := by omega
  have hl' : l ≤ N := by omega
  obtain ⟨c,hc,he⟩ := odd_coefficient hs hq hN
  refine ⟨c,hc,?_⟩
  obtain ⟨A,hz⟩ := (quad_rank W).evaluate s hp hk (by decide) (by linarith)
  have hu (b : ℝ) : b • A = (b:ℂ) • A := by
    apply ContinuousLinearMap.ext
    intro v
    rw [smul_apply,smul_apply,Complex.coe_smul]
  apply smul_right_injective (Op N) (by norm_num : (3:ℂ) ≠ 0)
  change (3:ℂ) • change s (component Z W) j k l = (3:ℂ) • (c:ℂ) • peak s (odd W) k l
  rw [←change_tensor s hp hl' hs hq,smul_comm (3:ℂ) (c:ℂ),←odd_top s hw hW hp hk hl',
    change,hz _ (by omega) h₁,hz _ h₀ (by omega),hz _ (by omega) le_rfl,
    site_next,top_coord hl',hu,hu,hu]
  have hm := congrArg (fun x : ℝ => (x:ℂ) • A) he
  simp only [Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sub] at hm
  exact Eq.trans (by module) (hm.trans (by module))

theorem peak_adjoint (T : Op N) (k l : ℕ) :
    star (peak s T k l) = peak s (star T) l k := by
  rw [peak,peak,star_mul,star_mul,star_star,mul_assoc]

theorem odd_change_rev (hw : Regular W) (hW : W.IsSymm) (hn : 16 ≤ N) (hk : 4*k ≤ N)
    (hl : l+1=k) (hj : central N j) :
    ∃ c : ℝ, |c| ≤ 16 ∧ change s (component Z W) j k l =
      (c:ℂ) • peak s (star (odd W)) k l := by
  obtain ⟨c,hc,he⟩ := odd_change s hw hW hn hk hl hj
  refine ⟨c,hc,?_⟩
  rw [←change_adjoint s (component_star z_axis W),he,star_smul _ (peak s _ _ _),
    Complex.star_def,Complex.conj_ofReal,peak_adjoint]

end Angular
end Squeezing.WeakAxis
