module

public import Squeezing.GraphEnergySharpTorque

@[expose] public section

/-!
# Excitations about the polarized spin and weighted spin lengths
-/

noncomputable section
namespace Squeezing.Radius
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Conjecture Exchange CollectiveTraces QuarticThermal
open scoped InnerProductSpace

variable {N : ℕ} {A B W : Mat N} {d F K Δ : ℝ} {S : Single}

/-- Projection onto the spin opposite to the initial polarization. -/
def occ (i : Fin N) : Op N := ((1/2:ℝ):ℂ) • 1 - site X i

def number (N : ℕ) : Op N := ∑ i, occ i

def M (N : ℕ) (F : ℝ) : Op N := (F:ℂ) • 1 + number N

def nrow (a : Fin N → ℝ) : Op N := ∑ i, (a i : ℂ) • occ i

def field (A : Mat N) (S : Single) (i : Fin N) : Op N := row S (A i)

def count (A : Mat N) (i : Fin N) : Op N := nrow (A i)

def mass (U : Fin N → Op N) (v : Space N) : ℝ := ∑ i, ‖U i v‖^2

theorem mass_nn (U : Fin N → Op N) (v : Space N) : 0 ≤ mass U v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem occ_star (i : Fin N) : star (occ i) = occ i := by
  rw [occ,star_sub _ (site X i),star_smul _ (1:Op N),star_one,
    Complex.star_def,Complex.conj_ofReal,x_axis.site_star]

theorem occ_sq (i : Fin N) : occ i * occ i = occ i := by
  rw [occ,sub_mul,mul_sub,mul_sub]
  simp only [GibbsSymmetry.scalar_mul,GibbsSymmetry.mul_scalar,
    one_mul,mul_one,x_axis.site_square]
  push_cast
  module

theorem occ_eval (i : Fin N) (v : Space N) : expval (occ i) v = ‖occ i v‖^2 := by
  rw [←square_form (occ_star _),occ_sq]

theorem occ_nn (i : Fin N) (v : Space N) : 0 ≤ expval (occ i) v := by
  rw [occ_eval]
  exact sq_nonneg _

theorem number_star (N : ℕ) : star (number N) = number N := by
  simp only [number,star_sum_op,occ_star]

theorem site_sum (N : ℕ) (S : Single) : halfSpin N S = ∑ i : Fin N, site S i := by
  rw [halfSpin,sumLocal,Finset.smul_sum]
  rfl

theorem number_eq (N : ℕ) : number N = (((N:ℝ)/2:ℝ):ℂ) • 1 - jx N := by
  rw [number,x_halfSpin,site_sum]
  simp only [occ,Finset.sum_sub_distrib]
  congr 1
  apply ContinuousLinearMap.ext
  intro v
  simp only [smul_apply,one_apply_eq_self,← Finset.sum_smul]
  simp
  module

theorem number_eval (v : Space N) :
    expval (number N) v = ∑ i, ‖occ i v‖^2 := by
  simp only [number,eval_sum,occ_eval]

theorem number_nn (v : Space N) : 0 ≤ expval (number N) v := by
  rw [number_eval]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem M_star (N : ℕ) (F : ℝ) : star (M N F) = M N F := by
  rw [M,star_add _ (number N),star_smul _ (1:Op N),star_one,
    Complex.star_def,Complex.conj_ofReal,number_star]

theorem M_eval (F : ℝ) (v : Space N) :
    expval (M N F) v = F * ‖v‖^2 + expval (number N) v := by
  rw [M,form_add,expval_rsmul,eval_one]

theorem M_nn (hf : 0 ≤ F) (v : Space N) : 0 ≤ expval (M N F) v := by
  rw [M_eval]
  exact add_nonneg (by positivity) (number_nn _)

theorem M_lo (F : ℝ) (v : Space N) : F * ‖v‖^2 ≤ expval (M N F) v := by
  rw [M_eval]
  exact le_add_of_nonneg_right (number_nn _)

theorem eval_le_norm (U : Op N) (v : Space N) : expval U v ≤ ‖v‖ * ‖U v‖ :=
  (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)

theorem M_lower (F : ℝ) (v : Space N) : F * ‖v‖ ≤ ‖M N F v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hv)
  rw [←mul_assoc,mul_comm ‖v‖ F,mul_assoc,←sq]
  exact (M_lo F v).trans (eval_le_norm _ v)

theorem nrow_star (a : Fin N → ℝ) : star (nrow a) = nrow a := by
  simp only [nrow,star_sum_op]
  apply Finset.sum_congr rfl
  intro i _
  rw [star_smul _ (occ i),occ_star,Complex.star_def,Complex.conj_ofReal]

theorem nrow_eval (a : Fin N → ℝ) (v : Space N) :
    expval (nrow a) v = ∑ i, a i * expval (occ i) v := by
  simp only [nrow,eval_sum,expval_rsmul]

theorem nrow_nn {a : Fin N → ℝ} (ha : ∀ i, 0 ≤ a i) (v : Space N) :
    0 ≤ expval (nrow a) v := by
  rw [nrow_eval]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (occ_nn _ _)

theorem nrow_eq (a : Fin N → ℝ) :
    nrow a = (((∑ i, a i)/2:ℝ):ℂ) • 1 - row X a := by
  simp only [nrow,occ,row,GibbsSymmetry.scalar_sub,Finset.sum_sub_distrib,smul_smul]
  congr 1
  apply ContinuousLinearMap.ext
  intro v
  simp only [smul_apply,← Finset.sum_smul,← Finset.sum_mul]
  push_cast
  module

theorem dot_le (i j : Fin N) (v : Space N) :
    expval (site X i * site X j) v + expval (site Y i * site Y j) v +
        expval (site Z i * site Z j) v ≤
        (1/4 + (if i = j then 1/2 else 0)) * ‖v‖^2 := by
  have he : site X i * site X j + site Y i * site Y j + site Z i * site Z j =
      ((1/4:ℝ):ℂ) • HybridCap.dotOp i j := by
    simp only [site,GibbsSymmetry.scalar_mul,GibbsSymmetry.mul_scalar,HybridCap.dotOp]
    push_cast
    module
  rw [← form_add,← form_add,he,expval_rsmul,expval]
  by_cases hij : i = j
  · subst j
    rw [HybridCap.pauli_same,inner_smul_right]
    simp [← Complex.ofReal_pow]
    ring_nf
    exact le_rfl
  have h := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜:=ℂ) v
    (permute (Equiv.swap i j) v))
  rw [(permute _).norm_map] at h
  rw [HybridCap.pauli_pair i j hij,inner_sub_right,inner_smul_right]
  simp [hij,← Complex.ofReal_pow]
  linarith only [h]


theorem row_expand (hs : Axis S) (a : Fin N → ℝ) (v : Space N) :
    ‖row S a v‖^2 = ∑ i, ∑ j, (a i * a j) * expval (site S i * site S j) v := by
  rw [← square_form (hs.row_star _),row_product]
  simp only [eval_sum,← Complex.ofReal_mul,expval_rsmul]

theorem spin_cap {a : Fin N → ℝ} (ha : ∀ i, 0 ≤ a i) (v : Space N) :
    ‖row X a v‖^2 + ‖row Y a v‖^2 + ‖row Z a v‖^2 ≤
      ((∑ i, a i)^2 / 4 + (∑ i, a i ^ 2) / 2) * ‖v‖^2 := by
  rw [row_expand x_axis,row_expand y_axis,row_expand z_axis]
  simp only [← Finset.sum_add_distrib,← mul_add]
  refine le_trans (b:=∑ i, ∑ j, (a i * a j) *
    ((1/4 + (if i = j then 1/2 else 0)) * ‖v‖^2)) (Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (dot_le _ _ _) (mul_nonneg (ha i) (ha j))) ?_
  simp only [←mul_assoc,mul_add,Finset.sum_add_distrib,mul_ite,mul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,← Finset.sum_mul,← Finset.mul_sum,sq]
  exact le_of_eq (by ring)

theorem nrow_square (a : Fin N → ℝ) (v : Space N) :
    ‖row X a v‖^2 = (∑ i, a i)^2 / 4 * ‖v‖^2 -
       (∑ i, a i) * expval (nrow a) v + ‖nrow a v‖^2 := by
  have he : row X a = (((∑ i, a i)/2:ℝ):ℂ) • 1 - nrow a := by
    rw [nrow_eq,sub_sub_cancel]
  rw [← square_form (x_axis.row_star _),he,sub_mul,mul_sub,mul_sub]
  simp only [GibbsSymmetry.scalar_mul,GibbsSymmetry.mul_scalar,one_mul,mul_one,
    eval_sub,expval_rsmul,eval_one,square_form (nrow_star _)]
  ring

theorem row_cap {a : Fin N → ℝ} (ha : ∀ i, 0 ≤ a i) (v : Space N) :
    ‖nrow a v‖^2 + ‖row Y a v‖^2 + ‖row Z a v‖^2 ≤
      (∑ i, a i) * expval (nrow a) v + (∑ i, a i ^ 2) / 2 * ‖v‖^2 := by
  have h := spin_cap ha v
  rw [nrow_square] at h
  linarith only [h]

theorem row_budget {a : Fin N → ℝ} {u b : ℝ} (ha : ∀ i, 0 ≤ a i)
    (hr : ∑ i, a i ≤ u) (hb : ∀ i, a i ≤ b) (v : Space N) :
    ‖nrow a v‖^2 + ‖row Y a v‖^2 + ‖row Z a v‖^2 ≤
      u * expval (nrow a) v + b * (∑ i, a i) / 2 * ‖v‖^2 := by
  apply (row_cap ha v).trans
  apply add_le_add (mul_le_mul_of_nonneg_right hr (nrow_nn ha v))
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (sq _).le.trans (mul_le_mul_of_nonneg_right (hb i) (ha i))


theorem row_total {ι : Type} [Fintype ι] (a : ι → Fin N → ℝ)
    {w : ℝ} (hc : ∀ j, ∑ i, a i j ≤ w) (v : Space N) :
    ∑ i, expval (nrow (a i)) v ≤ w * expval (number N) v := by
  simp only [nrow_eval,number,eval_sum]
  rw [Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hc j) (occ_nn _ _)

theorem window_cap {ι : Type} [Fintype ι] (a : ι → Fin N → ℝ)
    {u w : ℝ} (hd : 0 ≤ d) (hu : 0 ≤ u) (ha : ∀ i j, 0 ≤ a i j)
    (hr : ∀ i, ∑ j, a i j ≤ u) (hc : ∀ j, ∑ i, a i j ≤ w)
    (hb : ∀ i j, a i j ≤ d*u) (v : Space N) :
    (∑ i, ‖nrow (a i) v‖^2) + (∑ i, ‖row Y (a i) v‖^2) + (∑ i, ‖row Z (a i) v‖^2) ≤
      u*w * expval (M N (N*d)) v := by
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine (Finset.sum_le_sum fun i _ => row_budget (ha i) (hr i) (hb i) v).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,← Finset.sum_div,
    ← Finset.mul_sum,M_eval, mul_add,mul_comm _ (expval (number N) _),add_comm _ (_*(_*_))]
  have h1 := mul_le_mul_of_nonneg_left (row_total a hc v) hu
  have h2 : ∑ i, ∑ j, a i j ≤ N * w := by
    rw [Finset.sum_comm]
    simpa using Finset.sum_le_sum (s:=Finset.univ) fun j _ => hc j
  have h3 : 0 ≤ ∑ i, ∑ j, a i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ha i j
  have h4 := mul_le_mul_of_nonneg_left ((half_le_self h3).trans h2)
    (show 0 ≤ d*u*‖v‖^2 by positivity)
  linarith only [h1,h4]

/-- A block of local averages at maximal single-site weight `d`. -/
structure Averages (A : Mat N) (d : ℝ) : Prop where
  nn : ∀ i j, 0 ≤ A i j
  rows : ∀ i, ∑ j, A i j = 1
  cols : ∀ j, ∑ i, A i j = 1
  cap : ∀ i j, A i j ≤ d
  positive : 0 ≤ d
  bounded : d ≤ 1
  scale : 1 ≤ N*d

theorem Averages.cap_sum (h : Averages A d) (v : Space N) :
    mass (count A) v + mass (field A Y) v + mass (field A Z) v ≤
      expval (M N (N*d)) v := by
  simpa only [mass,count,field,mul_one,one_mul] using
    window_cap (fun i => A i) (u:=1) (w:=1) h.positive zero_le_one h.nn
      (fun i => (h.rows i).le) (fun j => (h.cols j).le)
      (fun i j => (h.cap i j).trans (mul_one _).symm.le) v

theorem Averages.cap_field (h : Averages A d) (hs : S = Y ∨ S = Z) (v : Space N) :
    mass (field A S) v ≤ expval (M N (N*d)) v := by
  rcases hs with rfl | rfl <;>
    linarith only [h.cap_sum v,mass_nn (count A) v,mass_nn (field A Y) v,mass_nn (field A Z) v]

end Squeezing.Radius
