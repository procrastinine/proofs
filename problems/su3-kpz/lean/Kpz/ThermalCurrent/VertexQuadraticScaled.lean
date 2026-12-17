import Kpz.ThermalCurrent.VertexQuadraticAlphabet

/-!
# Bounds on the scaled coupling and its first two commutators
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

namespace Quadratic

variable (P : Quadratic V α s h)


open Kpz.ThermalTransport.Auxiliary
open scoped MatrixOrder ComplexOrder


def size (h : ℝ) := (1+h/2)^2

def rate (V : Rep G (Fin d)) (h : ℝ) :=
  2*‖V.T‖*(1+size h+(size h)^2)

lemma size_pos (hh : 0 < h) : 0 < size h := by unfold size; positivity

lemma rate_nonneg (V : Rep G (Fin d)) (h : ℝ) : 0 ≤ rate V h := by
  unfold rate size
  positivity

lemma width_le (hh : 0 < h) (hs : 1 ≤ s) : width s h ≤ (1+h/2)*s := by
  have he : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  unfold width
  nlinarith

private lemma site_est (X : PairM α (Fin d)) (a : Fin N) :
    ‖adM (siteR V a) X‖ ≤ 2*‖V.T‖ * ‖X‖ := by
  have hv : ‖siteR (ι:=α) V a‖ ≤ ‖V.T‖ := (norm_siteHom α _).trans (norm_le_pi_norm _ _)
  rw [ad_apply]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
  rw [mul_comm ‖X‖,← two_mul,mul_assoc 2 ‖V.T‖]
  gcongr

private lemma sym_est (X Y : Mat α) :
    ‖(-(1/2):ℂ) • (X * Y + Y * X)‖ ≤ ‖X‖ * ‖Y‖ := by
  rw [norm_smul,norm_neg,show ‖(1/2:ℂ)‖ = 1/2 by norm_num]
  linarith [norm_add_le (X * Y) (Y * X),norm_mul_le X Y,norm_mul_le Y X]

private lemma ad_sym_est (Z X Y : Mat α) :
    ‖adM Z ((-(1/2):ℂ) • (X * Y + Y * X))‖ ≤
      ‖adM Z X‖ * ‖Y‖ + ‖X‖ * ‖adM Z Y‖ := by
  have he : adM Z ((-(1/2):ℂ) • (X * Y + Y * X)) =
      (-(1/2):ℂ) • (adM Z X * Y + Y * adM Z X) +
      (-(1/2):ℂ) • (X * adM Z Y + adM Z Y * X) := by
    rw [map_smul,map_add,ad_mul,ad_mul]
    module
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (sym_est _ _) (sym_est _ _))

variable [Nonempty α] [NeZero d]

omit [Nonempty α] [NeZero d] in
private lemma scaled_bound (X : PairM α (Fin d)) (hh : 0 < h) (hs : 1 ≤ s)
    (hx : ‖X‖ ≤ (width s h)^2/4) :
    ‖((s:ℂ)^2)⁻¹ • X‖ ≤ size h := by
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  rw [norm_smul,norm_inv,norm_pow,Complex.norm_natCast,inv_mul_le_iff₀ (by positivity),size]
  have ht := pow_le_pow_left₀ (width_pos s hh).le (width_le hh hs) 2
  rw [mul_pow] at ht
  linarith [sq_nonneg (width s h)]

lemma norm_scaled (hs : 1 ≤ s) (i : Bool) : ‖P.scaled i‖ ≤ size h := by
  cases i
  · change ‖(s:ℂ)⁻¹ • P.W‖ ≤ size h
    have hh := P.pos
    have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
    rw [norm_smul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ hs',size]
    exact P.norm_W.trans ((width_le hh hs).trans
      (by rw [mul_comm]; gcongr; nlinarith))
  exact scaled_bound P.Y P.pos hs P.norm_Y

lemma norm_even (hs : 1 ≤ s) : ‖P.even‖ ≤ size h := scaled_bound P.C P.pos hs P.norm_C

lemma norm_ad_even (hs : 1 ≤ s) (Z : PairM α (Fin d)) :
    ‖adM Z P.even‖ ≤ size h * ‖adM Z (P.scaled false)‖ := by
  let W := P.scaled false
  have hz : adM Z 1 = 0 := by simp [ad_apply]
  rw [P.even_eq,map_sub,map_smul,map_smul,map_smul,hz,smul_zero,smul_zero,zero_sub,
    ← neg_smul,ad_mul]
  exact (sym_est (adM Z W) W).trans (by rw [mul_comm]; gcongr; exact P.norm_scaled hs _)

lemma first_scaled (hs : 1 ≤ s) (i j : Bool) (a : Fin N) :
    ‖adM (auxHom α (Fin d) (P.letter j a)) (P.scaled i)‖ ≤ rate V h / s := by
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  rw [ad_skew,norm_neg,le_div_iff₀ hs',mul_comm,← Complex.norm_natCast,← norm_smul,
    P.scaled_action,rate]
  split
  · refine (sym_est _ _).trans ((mul_le_mul (P.norm_even hs)
      ((site_est _ _).trans (mul_le_mul_of_nonneg_left (P.norm_scaled hs _) (by positivity)))
      (norm_nonneg _) (size_pos P.pos).le).trans ?_)
    linarith [mul_nonneg (norm_nonneg V.T) (size_pos P.pos).le,norm_nonneg V.T]
  refine (site_est _ _).trans (mul_le_mul_of_nonneg_left
    ((P.norm_scaled hs _).trans ?_) (by positivity))
  linarith [sq_nonneg (size h)]

lemma ad_scaled (hs : 1 ≤ s) (i j : Bool) (a : Fin N) (Z : Mat α) {t : ℝ}
    (ht : 0 ≤ t)
    (hm : ∀ k, ‖adM (auxHom α (Fin d) Z) (P.scaled k)‖ ≤ t) :
    ‖adM (auxHom α (Fin d) Z) (adM (auxHom α _ (P.letter j a)) (P.scaled i))‖ ≤
      rate V h * t / s := by
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hc : auxHom α (Fin d) Z * siteR V a = siteR V a * auxHom α (Fin d) Z :=
    aux_site_comm _ _
  rw [ad_skew (auxHom α _ (P.letter j a)),map_neg,norm_neg,le_div_iff₀ hs',mul_comm,
    ← Complex.norm_natCast,← norm_smul,← map_smul,P.scaled_action,rate]
  have hb := (size_pos P.pos).le
  split
  · refine (ad_sym_est _ _ _).trans ?_
    rw [ad_comm hc]
    refine (add_le_add
      (mul_le_mul ((P.norm_ad_even hs _).trans (mul_le_mul_of_nonneg_left (hm _) hb))
        ((site_est _ _).trans (mul_le_mul_of_nonneg_left (P.norm_scaled hs _) (by positivity)))
        (norm_nonneg _) (by positivity))
      (mul_le_mul (P.norm_even hs)
        ((site_est _ _).trans (mul_le_mul_of_nonneg_left (hm _) (by positivity)))
        (norm_nonneg _) hb)).trans ?_
    linarith [mul_nonneg (norm_nonneg V.T) ht]
  rw [ad_comm hc]
  refine (site_est _ _).trans ((mul_le_mul_of_nonneg_left (hm _) (by positivity)).trans ?_)
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by positivity) (by nlinarith)) ht

end Quadratic
end Kpz.ThermalCurrent
