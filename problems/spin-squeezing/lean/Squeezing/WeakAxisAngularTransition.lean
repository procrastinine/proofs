module

public import Squeezing.WeakAxisAngularCost
public import Squeezing.GraphSpinAngleCurrent

@[expose] public section

/-!
# A charge step on a prescribed input multiplet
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
variable (π : Fin (r+1) ≃ Fin N)
variable {d : ℝ}

variable (s : Ladders N)
variable {u b' : ℕ}


def atTop (s : Ladders N) (u l : ℕ) (v : Space N) :=
  mapTo s (N-l) l (star (s.U u) v)

theorem atTop_norm (u l : ℕ) (v : Space N) (hu : C N u v = v) :
    ‖atTop s u l v‖ ≤ ‖v‖ := by
  exact (map_bound s _ _ _).trans ((norm_source s u v).trans_eq (congrArg norm hu))

theorem atTop_form (hn : 0 < N) (hK : Rotational K)
    (hu : C N u v = v) (hl : P N l v = v) (hj : l ≤ u) (hi : u ≤ N-l) :
    expval K (atTop s u l v) = expval K v := by
  rw [atTop,←record_form,←all_rotational s hK hn hj hi,←from_record s K u l v hl,hu]

theorem atTop_cost (hn : 0 < N) (hK : Rotational K)
    (hu : C N u v = v) (hl : P N l v = v) (hj : l ≤ u) (hi : u ≤ N-l) (W : Mat N) (j : ℕ) :
    cost W K d j l (atTop s u l v) ≤ cost W K d j l v := by
  rw [cost,cost,atTop_form s hn hK hu hl hj hi]
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (norm_nonneg _) (atTop_norm s u l v hu) 2) (level_nn W j l)) le_rfl

theorem from_peak (hw : Regular W) (hn : 0 < N) (hK : Rotational K)
    (hcost : ∀ y, expval (links π) y ≤ d*expval K y)
    (hu : C N u v = v) (hl : P N l v = v) (hj : l ≤ u) (hi : u ≤ N-l)
    (ht : T = odd W ∨ T = star (odd W)) (hc : |c| ≤ 16) (k j : ℕ) :
    ‖((c:ℂ) • peak s T k l) (star (s.U u) v)‖^2 ≤
      16^2 * 66 * cost W K d j l v := by
  have he : jz N (atTop s u l v) = (spin N l:ℂ) • atTop s u l v :=
    (peak_input s hn (by omega : l ≤ N) _).1
  have hh := (odd_bound π hw he hcost j ht).trans
    (mul_le_mul_of_nonneg_left (atTop_cost s hn hK hu hl hj hi W j) (by norm_num))
  have hz : ‖star (mapTo s (N-k) k)‖ ≤ 1 := by rw [star_norm]; exact map_norm s _ _
  have hx : ‖peak s T k l (star (s.U u) v)‖ ≤ ‖T (atTop s u l v)‖ := by
    rw [peak,mul_apply_eq_comp,mul_apply_eq_comp]
    exact ((star (mapTo s (N-k) k)).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hz)
  rw [smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,mul_assoc (16^2:ℝ)]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hc 2)
    ((pow_le_pow_left₀ (norm_nonneg _) hx 2).trans hh) (sq_nonneg _) (by norm_num)

theorem promoted_even (hw : Regular W) (hn : 16 ≤ N) (hl : 4*l ≤ N) (hk : 4*k ≤ N)
    (h : k=l ∨ k+2=l ∨ l+2=k) (hj : central N j) :
    ‖change s (component Z W) j k l‖^2 ≤ 54*16384^2*levelCost W j l := by
  rcases h with he|he|he
  · linarith only [even_change s hw hn hl (Or.inl he) hj,level_nn W j l]
  · linarith only [even_change s hw hn hl (Or.inr he) hj,level_nn W j l]
  rw [←star_norm,change_adjoint s (component_star z_axis W)]
  have ht : (k:ℝ)+1 ≤ 3*((l:ℝ)+1) := by
    rw [←he,Nat.cast_add,Nat.cast_ofNat]
    linarith [Nat.cast_nonneg (α:=ℝ) l]
  have hm : levelCost W j k ≤ 27*levelCost W j l := by
    have hx := pow_le_pow_left₀ (by positivity) ht 3
    have hq := mul_le_mul_of_nonneg_left ht (show 0 ≤ amplitude W^2*(1+chargeAt N j^2/N)
      by positivity)
    unfold levelCost
    have hv := div_le_div_of_nonneg_right hx (Nat.cast_nonneg (α:=ℝ) N)
    rw [mul_pow,mul_div_assoc] at hv
    linarith only [hq,hv,
      show 0 ≤ amplitude W^2*((l:ℝ)+1)*(1+chargeAt N j^2/N) by positivity]
  linarith only [hm,even_change s hw hn hk (Or.inr he) hj]

theorem input_step (hw : Regular W) (hW : W.IsSymm) (hn : 16 ≤ N) (hK : Rotational K)
    (hcost : ∀ y, expval (links π) y ≤ d*expval K y)
    (hl : 4*l ≤ N) (hk : 4*k ≤ N) (h₁ : k ≤ l+2) (h₂ : l ≤ k+2)
    (hj : central N j) (hu : C N u v = v) (hp : P N l v = v) (hi : u=j ∨ u=j+1) :
    ‖change s (component Z W) j k l (star (s.U u) v)‖^2 ≤
      2^34 * cost W K d j l v := by
  obtain ⟨_,_,_,ha,hb⟩ := central_range hn hl hj
  have hz := cost_nn π hcost W j l v
  by_cases h₃ : k+1=l
  · obtain ⟨c,hc,he⟩ := odd_change s hw hW hn hl h₃ hj
    rw [he]
    linarith only [hz,from_peak π s hw (by omega) hK hcost hu hp (by omega) (by omega)
      (Or.inl rfl) hc k j]
  by_cases h₄ : l+1=k
  · obtain ⟨c,hc,he⟩ := odd_change_rev s hw hW hn hk h₄ hj
    rw [he]
    linarith only [hz,from_peak π s hw (by omega) hK hcost hu hp (by omega) (by omega)
      (Or.inr rfl) hc k j]
  have he := promoted_even s hw hn hl hk (by omega) hj
  have ht := (norm_source s u v).trans_eq (congrArg norm hu)
  refine (pow_le_pow_left₀ (norm_nonneg _) ((change s (component Z W) j k l).le_opNorm
    (star (s.U u) v)) 2).trans ?_
  rw [mul_pow]
  refine le_trans (mul_le_mul he (pow_le_pow_left₀ (norm_nonneg _) ht 2)
    (sq_nonneg _) (mul_nonneg (by norm_num) (level_nn W j l))) ?_
  linarith only [hz,cost_lower π hcost W j l v]

end Angular
end Squeezing.WeakAxis
