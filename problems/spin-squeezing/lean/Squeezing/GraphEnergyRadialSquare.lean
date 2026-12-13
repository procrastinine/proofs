module

public import Squeezing.GraphEnergyRadialAlgebra

@[expose] public section

/-!
# The second moment and its local field commutator
-/

noncomputable section
namespace Squeezing.GraphEnergy.Radial
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert
open Conjecture Exchange CollectiveTraces QuarticThermal QuarticThermal.Distance
open scoped InnerProductSpace

variable {N : ℕ} {ι : Type} [Fintype ι]

open MeanField HybridGibbs
open WeightedTorque
open Complex (I)
variable {P : Mat N} {u v c : ℝ} {A B : Single}
  {b : OrthonormalBasis ι ℂ (Space N)} {g q : ι → ℝ}

theorem current_star (hp : Regular P c) (i : Fin N) :
    star (current P i) = current P i := by
  rw [current,star_sub (site X i * row Y (P i)) (site Y i * row X (P i)),
    star_mul (site X i) (row Y (P i)),star_mul (site Y i) (row X (P i)),x_axis.site_star,
    y_axis.site_star,x_axis.row_star,y_axis.row_star,(site_field hp X Y i).eq,
    (site_field hp Y X i).eq]

theorem product_swap {U L K V : Op N} (h : Commute L K) :
    U*L*(K*V) = U*K*(L*V) := by
  rw [mul_assoc,mul_assoc,←mul_assoc L K,←mul_assoc K L,h.eq]

def cross (P : Mat N) (i : Fin N) : Op N :=
  site X i * site Y i * ad (row X (P i)) (row Y (P i))

theorem current_square (hp : Regular P c) (i : Fin N) :
    current P i * current P i =
      (1/4:ℂ) • (row X (P i) * row X (P i) + row Y (P i) * row Y (P i)) +
        cross P i := by
  rw [current,sub_mul,mul_sub,mul_sub,product_swap (site_field hp X Y i).symm,
    product_swap (site_field hp Y Y i).symm,product_swap (site_field hp X X i).symm,
    product_swap (site_field hp Y X i).symm,x_axis.site_square,y_axis.site_square,
    Sharp.site_anti (Sharp.reverse_anti xy_anti),neg_mul (site X i * site Y i),
    GibbsSymmetry.scalar_mul,GibbsSymmetry.scalar_mul,one_mul,one_mul,cross,ad_eq,mul_sub]
  module

theorem comm_fields (hp : Regular P c) (ha : Axis A) (hb : Axis B) (i : Fin N) :
    ‖ad (row A (P i)) (row B (P i))‖ ≤ rowSq P i / 2 := by
  have h := off_commutator_norm (x:=P) (y:=P) ha hb i
  rw [row_split,row_split,hp.hollow,Complex.ofReal_zero,zero_smul ℂ (site A i),
    zero_smul ℂ (site B i),sub_zero,sub_zero] at h
  exact h.trans_eq (by ring)

theorem norm_cross (hp : Regular P c) (i : Fin N) :
    ‖cross P i‖ ≤ rowSq P i / 8 := by
  have hh := (norm_mul_le (site X i) (site Y i)).trans
    (mul_le_mul (x_axis.site_norm i) (y_axis.site_norm i) (norm_nonneg _) (by norm_num))
  exact (norm_mul_le _ _).trans ((mul_le_mul hh (comm_fields hp x_axis y_axis i)
    (norm_nonneg _) (by norm_num)).trans_eq (by ring))

theorem second_residue (hp : Regular P c) (w : Space N) (hw : ‖w‖=1) :
    |∑ i, expval (cross P i) w| ≤ frob P / 8 := by
  rw [frob,Finset.sum_div]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => (norm_bound _ _ hw).trans (norm_cross hp i))

theorem acceleration (hp : Regular P c) (u v : ℝ) (w : Space N) (l : Fin N) :
    ‖ad (coupling P u v) (site Z l) w‖^2 =
      u^2 * (‖row X (P l) w‖^2 + ‖row Y (P l) w‖^2 + 4*expval (cross P l) w) := by
  rw [spin_z hp,smul_apply,norm_smul,mul_pow,norm_mul,mul_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,norm_mul,Complex.norm_I,Complex.norm_ofNat,
    ←square_form (current_star hp l),current_square hp,form_add,
    show (1/4:ℂ) = ((1/4:ℝ):ℂ) by push_cast; rfl,expval_rsmul,form_add,
    square_form (x_axis.row_star _),square_form (y_axis.row_star _)]
  ring

theorem second_row (hp : Regular P c)
    (hg : ∀ i, coupling P u v (b i) = (g i:ℂ) • b i) (i : ι) :
    ∑ j, transition b g i j * gap g i j^2 =
      law g (-1) i * (u^2 * (expval (component X (P^2)) (b i) +
        expval (component Y (P^2)) (b i) + 4*∑ l, expval (cross P l) (b i))) := by
  simp only [transition,mul_assoc,Finset.sum_mul,←Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [second_site (generator_sym P u v) hg,acceleration hp,
    ←Finset.mul_sum,Finset.sum_add_distrib,component_norms x_axis hp.symm,
    component_norms y_axis hp.symm]


end Squeezing.GraphEnergy.Radial
