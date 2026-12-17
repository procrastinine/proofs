import Kpz.ThermalRegister.CurrentPairs
import Kpz.ThermalRegister.CurrentSecond

/-!
# Uniform estimates for a block of arbitrary length

Only the two first selected sites are expanded. The rest of the sweep
is estimated by the exact recursion in the register weights. This gives
an operator norm error proportional to the normalized Hilbert--Schmidt
norm of the register observable, without a restriction to the adjoint
subspace.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open Kpz.ThermalVertex Kpz.ThermalCurrent.Sparse
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalRegister.Response

variable {N d n : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {V : Rep G (Fin d)} {i : Fin n} {M : Joint α d n} {E : Finset (Fin n)}
    {ι : Type} {L : ι → Mat α} {ε a b c : ℝ} {X Y : Mat α}
    {t C K : ℝ} {A : PairM α (Fin d)} {R : Gate α d} {H : Mat α}

open Kpz.Profile (normalizedHS normalizedHS_nonneg)

def base (d : ℕ) (C : ℝ) := (Fintype.card (Index d):ℝ) * 2 * (d:ℝ)^2 * (2*C)

def factor (d n : ℕ) (C K t : ℝ) :=
  secondSize C K * (1 + n * base d C) * Real.exp (n * base d C * t)

def envelope (d n : ℕ) (C K t : ℝ) :=
  (n:ℝ)^2 * (Fintype.card (Index d):ℝ)^2 * factor d n C K t

lemma base_nonneg (d : ℕ) (hc : 0 ≤ C) : 0 ≤ base d C := by unfold base; positivity

lemma factor_nonneg (d n : ℕ) (hc : 0 ≤ C) (hk : 0 ≤ K) (t : ℝ) : 0 ≤ factor d n C K t := by
  have := size_nonneg hc hk
  have := base_nonneg d hc
  unfold factor
  positivity

lemma envelope_nonneg (d n : ℕ) (hc : 0 ≤ C) (hk : 0 ≤ K) (t : ℝ) :
    0 ≤ envelope d n C K t := by
  have := factor_nonneg d n hc hk t
  unfold envelope
  positivity

lemma exp_error {x : ℝ} : Real.exp x - 1 ≤ x * Real.exp x := by
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at he
  linarith

def coefficient (A : PairM α (Fin d)) (Z : Mat α) (t : ℝ) (p q : Index d) : ℂ :=
  ntr (cubic ((t:ℂ) • A) p q * Z)

namespace Expansion

variable (h : Expansion L ε t C R A)
include h

lemma rate_bound : rate R ≤ base d C * t := by
  rw [rate,charge,base]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h.op_norm
    (by norm_num : (0:ℝ) ≤ 2)) (Nat.cast_nonneg _)).trans_eq ?_
  ring

lemma growth (E : Finset (Fin n)) :
    (1 + rate R)^E.card ≤ Real.exp (n * base d C * t) := by
  have hc := base_nonneg d h.nonneg
  have ht := h.small
  have hr := rate_nonneg R
  have hn : (E.card:ℝ) ≤ n := by
    have hn := Finset.card_le_univ E
    rw [Fintype.card_fin] at hn
    exact_mod_cast hn
  refine (pow_le_pow_left₀ (by positivity : 0 ≤ 1 + rate R)
    ((add_le_add le_rfl h.rate_bound).trans (show 1 + base d C * t ≤ Real.exp (base d C * t) by
      rw [add_comm]; exact Real.add_one_le_exp _)) E.card).trans ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp,← mul_assoc]
  gcongr

variable [NeZero d] [Nonempty α] (hK : 0 ≤ K) (hH : Smooth L ε (H-1) (K*t^2)) (Z : Mat α)
include hK hH

lemma block_size (p q : Index d) (E : Finset (Fin n)) :
    ‖moment R Z (weight R q (weight R p H)) E‖ ≤ ε^2 * t^3 * normalizedHS Z * factor d n C K t := by
  have hc := base_nonneg d h.nonneg
  have ht := h.small
  have hr := rate_nonneg R
  have hs := size_nonneg h.nonneg hK
  have hz := normalizedHS_nonneg Z
  refine (bound ..).trans ((mul_le_mul (h.second_bound hK hH p q)
    (mul_le_mul_of_nonneg_left (h.growth E) hz) (by positivity) (by positivity)).trans ?_)
  unfold factor
  conv_lhs => rhs; rhs; rw [← one_mul (Real.exp _)]
  rw [show ε^2 * secondSize C K * t^3 * (normalizedHS Z * (1 * Real.exp (n * base d C * t))) =
    ε^2 * t^3 * normalizedHS Z * (secondSize C K * 1 * Real.exp (n * base d C * t)) by ring]
  gcongr
  exact le_add_of_nonneg_right (by positivity)

lemma block_error (p q : Index d) (E : Finset (Fin n)) :
    ‖moment R Z (weight R q (weight R p H)) E - coefficient A Z t p q • 1‖ ≤
      ε^2 * t^4 * normalizedHS Z * factor d n C K t := by
  have hc := base_nonneg d h.nonneg
  have ht := h.small
  have hr := rate_nonneg R
  have hs := size_nonneg h.nonneg hK
  have hz := normalizedHS_nonneg Z
  have he := second_nonneg h.nonneg hK
  let D := weight R q (weight R p H)
  have h₁ : ‖moment R Z D E - ntr (D*Z) • 1‖ ≤
      ε^2 * secondSize C K * t^3 * normalizedHS Z *
        (n * base d C * t * Real.exp (n * base d C * t)) := by
    refine (error ..).trans (mul_le_mul
      (mul_le_mul_of_nonneg_right (h.second_bound hK hH _ _) hz)
      ((sub_le_sub (h.growth E) le_rfl).trans exp_error) ?_ (by positivity))
    exact sub_nonneg.mpr (one_le_pow₀ (le_add_of_nonneg_right hr))
  have h₂ : ‖ntr (D*Z) • (1 : Obs d n) - coefficient A Z t p q • 1‖ ≤
      ε^2 * secondSize C K * t^4 * normalizedHS Z * Real.exp (n * base d C * t) := by
    rw [← sub_smul,norm_smul,norm_one,mul_one,coefficient,← ntr_sub,← Matrix.sub_mul]
    refine (norm_ntr_mul _ _).trans ((mul_le_mul_of_nonneg_right
      (h.second_error hK hH p q) hz).trans ?_)
    have hs' : secondError C K ≤ secondSize C K :=
      le_add_of_nonneg_right (by have := h.nonneg; positivity)
    exact (le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp (by positivity : 0 ≤ n * base d C * t))).trans (by gcongr)
  refine ((norm_sub_le_norm_sub_add_norm_sub _ (ntr (D*Z) • (1 : Obs d n)) _).trans (add_le_add h₁ h₂)).trans_eq ?_
  unfold factor
  ring

theorem multiple_size (n : ℕ) :
    ‖multiple R Z H (univ : Finset (Fin n))‖ ≤
      ε^2 * t^3 * normalizedHS Z * envelope d n C K t := by
  have ht := h.small
  have hz := normalizedHS_nonneg Z
  have hf := factor_nonneg d n h.nonneg hK t
  have hb : 0 ≤ ε^2 * t^3 * normalizedHS Z * factor d n C K t := by positivity
  have he := approx R Z H 0 hb (fun p q S => by
    simpa only [Pi.zero_apply,zero_smul,sub_zero] using h.block_size hK hH Z p q S)
    (univ : Finset (Fin n))
  rw [pairs_zero,sub_zero,card_univ,Fintype.card_fin] at he
  exact he.trans_eq (by unfold envelope; ring)

theorem multiple_error (n : ℕ) :
    ‖multiple R Z H (univ : Finset (Fin n)) - pairs (twoTerm (coefficient A Z t)) univ‖ ≤
      ε^2 * t^4 * normalizedHS Z * envelope d n C K t := by
  have hz := normalizedHS_nonneg Z
  have hf := factor_nonneg d n h.nonneg hK t
  have hb : 0 ≤ ε^2 * t^4 * normalizedHS Z * factor d n C K t := by positivity
  have he := approx R Z H (coefficient A Z t) hb (h.block_error hK hH Z)
    (univ : Finset (Fin n))
  rw [card_univ,Fintype.card_fin] at he
  exact he.trans_eq (by unfold envelope; ring)

end Expansion

end Kpz.ThermalRegister.Response

