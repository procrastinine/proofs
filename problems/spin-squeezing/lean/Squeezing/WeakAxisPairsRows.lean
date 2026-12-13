module

public import Squeezing.WeakAxisPairsReplace

@[expose] public section

/-!
# Comparing the rows of two coupling matrices

An axial row is approximated by a single bond of prescribed strength.
The error depends on the mismatch of the signed row sums and on the
singlet energy of the original and replacement bonds.
-/

noncomputable section
namespace Squeezing.WeakAxis
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture GraphEnergy Mixed QuarticThermal
open scoped ComplexConjugate InnerProductSpace
open Complex (I)
variable {N : ℕ} {b : ℕ} {g a h : ℝ} {v w : Space N}

namespace Pairs
open Radius (occ occ_star occ_eval occ_sq occ_nn occ_commute number number_eval number_nn move)
open GibbsSymmetry (mul_scalar scalar_mul)
variable {W : Mat N} {i j k l : Fin N} {ℓ : ℝ}


open Radius (separation)
variable {s γ : ℝ}

def bondRow (W : Mat N) (v : Space N) (i : Fin N) := ∑ j, W i j*correlation v i j
def exchangeRow (W : Mat N) (v : Space N) (i : Fin N) :=
  ∑ j, |W i j| * separation v i j^2

def imbalance (W : Mat N) (γ : ℝ) (i : Fin N) := |(∑ j, W i j)-γ|
def rowDefect (W : Mat N) (γ : ℝ) := ∑ i, imbalance W γ i
def absoluteEnergy (W : Mat N) (v : Space N) := ∑ i, exchangeRow W v i

def allowance (W : Mat N) (γ s : ℝ) (v : Space N) (i : Fin N) :=
  s*exchangeRow W v i + (5/(4*s)+imbalance W γ i/4)*‖v‖^2

theorem exchangeRow_nn (W : Mat N) (v : Space N) (i : Fin N) :
    0 ≤ exchangeRow W v i := sum_nonneg fun _ _ => by positivity

theorem energy_nn (W : Mat N) (v : Space N) :
    0 ≤ absoluteEnergy W v := sum_nonneg fun _ _ => exchangeRow_nn W v _

theorem allowance_nn (W : Mat N) (γ : ℝ) (hs : 0 < s) (v : Space N) (i : Fin N) :
    0 ≤ allowance W γ s v i := by
  have := exchangeRow_nn W v i
  unfold allowance imbalance
  positivity

theorem row_cap (hw : Regular W) (v : Space N) (i : Fin N) :
    |bondRow W v i| ≤ ‖v‖^2/4 := by
  unfold bondRow
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp_rw [abs_mul]
  refine (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (corr_cap v i j) (abs_nonneg _)).trans ?_
  rw [←sum_mul]
  exact (mul_le_mul_of_nonneg_right (hw.rows i) (by positivity)).trans_eq (one_mul _)

theorem row_compare (hw : Regular W) (v : Space N) (γ : ℝ) (hk : i ≠ k) (hs : 0 < s) :
    |bondRow W v i - γ*correlation v i k| ≤
      allowance W γ s v i + s*separation v i k^2 := by
  let d := s*separation v i k^2 + 5/(4*s)*‖v‖^2
  have hd : 0 ≤ d := by unfold d; positivity
  have he : bondRow W v i - γ*correlation v i k =
      (∑ j, W i j*(correlation v i j - correlation v i k)) +
      ((∑ j, W i j)-γ)*correlation v i k := by
    simp only [bondRow,mul_sub,sum_sub_distrib,sub_mul,sum_mul]
    ring
  have hh (j : Fin N) : |W i j*(correlation v i j - correlation v i k)| ≤
      s*(|W i j| * separation v i j^2) + |W i j| * d := by
    by_cases hj : i = j
    · subst j
      simp [hw.hollow]
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (corr_bound v hj hk hs) (abs_nonneg _)).trans_eq
      (by unfold d; ring)
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add (abs_sum_le_sum_abs _ _) le_rfl |>.trans ?_)
  refine (add_le_add (sum_le_sum fun j _ => hh j) le_rfl).trans ?_
  rw [sum_add_distrib,←mul_sum,←sum_mul,abs_mul]
  have h1 := mul_le_mul_of_nonneg_right (hw.rows i) hd
  have h2 := mul_le_mul_of_nonneg_left (corr_cap v i k) (abs_nonneg ((∑ j,W i j)-γ))
  unfold allowance imbalance exchangeRow
  unfold d at h1 ⊢
  linarith only [h1,h2]


theorem sum_allowance (W : Mat N) (γ s : ℝ) (v : Space N) :
    ∑ i, allowance W γ s v i =
      s*absoluteEnergy W v + (5*N/(4*s) + rowDefect W γ/4)*‖v‖^2 := by
  simp only [allowance,absoluteEnergy,rowDefect,sum_add_distrib,←sum_mul,←sum_div,
    ←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem row_sum (W : Mat N) (v : Space N) :
    expval (component Z W) v = ∑ i, bondRow W v i := by
  simp only [component,eval_sum,expval_rsmul,bondRow,correlation]


theorem replace_rows {r : ℕ} (q : Fin (r+1) ≃ Fin N) (hw : Regular W) (v : Space N)
    (γ : ℝ) (hs : 0 < s) :
    |expval (component Z W) v -
      γ*(∑ e : Fin r, expval (site Z (q e.castSucc) * site Z (q e.succ)) v)| ≤
       s*(absoluteEnergy W v + expval (links q) v) +
       ((1+rowDefect W γ)/4+5*N/(4*s))*‖v‖^2 := by
  let A := allowance W γ s v
  have ha : (∑ e : Fin r, A (q e.castSucc)) ≤ ∑ i, A i := by
    rw [←Equiv.sum_comp q A,Fin.sum_univ_castSucc]
    exact le_add_of_nonneg_right (allowance_nn W γ hs v _)
  have hh (e : Fin r) := row_compare hw v γ
    (q.injective.ne (show e.castSucc ≠ e.succ by intro h; have := congrArg Fin.val h; simp at this)) hs
  rw [row_sum,←Equiv.sum_comp q (bondRow W v),Fin.sum_univ_castSucc,
    add_sub_right_comm,mul_sum,←sum_sub_distrib]
  refine (abs_add_le _ _).trans (add_le_add ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun e _ => hh e)) (row_cap hw v _)) |>.trans ?_
  rw [sum_add_distrib,←mul_sum]
  refine (add_le_add (add_le_add ha le_rfl) le_rfl).trans_eq ?_
  unfold A
  rw [sum_allowance,links_eval]
  unfold separation
  ring

end Pairs
end Squeezing.WeakAxis
