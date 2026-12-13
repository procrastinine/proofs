module

public import Squeezing.GraphEnergyForm

@[expose] public section

/-!
# Completion of the square at one site

The common weight is one plus the sum of absolute diagonal entries at
that site. This choice lets us put back the omitted site in each field,
while keeping its squared norm coefficient exactly one half.
-/

noncomputable section
namespace Squeezing.GraphEnergy
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert
open scoped InnerProductSpace

open QuarticThermal CollectiveTraces

variable {N : ℕ} {A : Single}

theorem weighted_square {p q r a b : ℝ}
    (hp : 0 ≤ p) (ha : 0 ≤ a) (hb : a ≤ b)
    (h : p ≤ q + a*r/2) :
    p^2 ≤ (1+b)*(q^2+a*r^2/4) := by
  have ht := pow_le_pow_left₀ hp h 2
  have hu := mul_nonneg ha (sq_nonneg (q-r/2))
  have hv := mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ q^2+a*r^2/4 by positivity)
  linarith only [ht,hu,hv]

theorem off_weight (ha : Axis A) (T : Mat N) (i : Fin N) (v : Space N)
    {b : ℝ} (hb : |T i i| ≤ b) :
    ‖row A (off T i) v‖^2 ≤ (1+b)*(‖row A (T i) v‖^2 + |T i i| * ‖v‖^2/4) := by
  refine weighted_square (norm_nonneg _) (abs_nonneg _) hb ?_
  rw [row_split,sub_apply,smul_apply]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  have hh := ((site A i).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (ha.site_norm i) (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans_eq (by ring)

theorem diagonal_restore (ha : Axis A) (T : Mat N) (i : Fin N) (v : Space N) :
    expval (site A i * row A (T i)) v = expval (term A T i) v / 2 + T i i / 4 * ‖v‖^2 := by
  have hh : ((1/2:ℝ):ℂ) • term A T i = site A i * row A (off T i) := by
    rw [site,term,GibbsSymmetry.scalar_mul]
    norm_num
  have he : site A i * row A (T i) =
      ((1/2:ℝ):ℂ) • term A T i + ((T i i/4:ℝ):ℂ) • (1:Op N) := by
    rw [hh,row_split,mul_sub,GibbsSymmetry.mul_scalar,ha.site_square,smul_smul,
      show (T i i:ℂ)*(1/4:ℂ) = ((T i i/4:ℝ):ℂ) by push_cast; ring,sub_add_cancel]
  rw [he,form_add,expval_rsmul,expval_rsmul,eval_one]
  ring

theorem scalar_bound {e p r b f m : ℝ} (hb : 0 ≤ b) (hf : 0 ≤ f)
    (he : e ≤ r*p)
    (hs : p^2 ≤ (1+b)*(m+b*r^2/4) + f/2*r^2) :
    e/2 + b/4*r^2 ≤ r^2/8 + m/2 + (f/4+b/2)*r^2 := by
  apply le_of_mul_le_mul_left _ (show 0 < 1+b by positivity)
  have hh := mul_le_mul_of_nonneg_left he (show 0 ≤ 1+b by positivity)
  have hh' := sq_nonneg (p-(1+b)*r/2)
  have ht := mul_nonneg (mul_nonneg hb hf) (sq_nonneg r)
  linarith only [hs,hh,hh',ht]

def rowForm (A : Single) (T : Mat N) (i : Fin N) (v : Space N) :=
  expval (site A i * row A (T i)) v

theorem local_bound (x y z : Mat N) (i : Fin N) (v : Space N) :
    rowForm X x i v + rowForm Y y i v + rowForm Z z i v ≤
      ‖v‖^2/8 + (‖row X (x i) v‖^2+‖row Y (y i) v‖^2+‖row Z (z i) v‖^2)/2 +
      ((rowSq x i + rowSq y i + rowSq z i)/4 + (|x i i|+|y i i|+|z i i|)/2)*‖v‖^2 := by
  let b := |x i i|+|y i i|+|z i i|
  let f := rowSq x i + rowSq y i + rowSq z i
  let m := ‖row X (x i) v‖^2+‖row Y (y i) v‖^2+‖row Z (z i) v‖^2
  have hx : |x i i| ≤ b := by unfold b; linarith only [abs_nonneg (y i i),abs_nonneg (z i i)]
  have hy : |y i i| ≤ b := by unfold b; linarith only [abs_nonneg (x i i),abs_nonneg (z i i)]
  have hz : |z i i| ≤ b := by unfold b; linarith only [abs_nonneg (x i i),abs_nonneg (y i i)]
  have hb : 0 ≤ b := (abs_nonneg _).trans hx
  have hf : 0 ≤ f := add_nonneg (add_nonneg (rowSq_nonneg _ _) (rowSq_nonneg _ _))
    (rowSq_nonneg _ _)
  let D := pauliRow x y z i
  have he : expval D v ≤ ‖v‖*‖D v‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm v (D v))
  have hs : ‖D v‖^2 ≤ (1+b)*(m+b*‖v‖^2/4) + f/2*‖v‖^2 := by
    refine (pauli_square x y z i v).trans ?_
    have hh := add_le_add (add_le_add (off_weight x_axis x i v hx)
      (off_weight y_axis y i v hy)) (off_weight z_axis z i v hz)
    refine (add_le_add hh le_rfl).trans_eq ?_
    unfold b f m
    ring
  have hu := scalar_bound hb hf he hs
  unfold D at hu
  rw [pauliRow,form_add,form_add] at hu
  unfold rowForm
  rw [diagonal_restore x_axis,diagonal_restore y_axis,diagonal_restore z_axis]
  have hd : x i i + y i i + z i i ≤ b :=
    add_le_add (add_le_add (le_abs_self _) (le_abs_self _)) (le_abs_self _)
  unfold b f m at hu
  unfold b at hd
  linarith only [hu,mul_le_mul_of_nonneg_right hd (sq_nonneg ‖v‖)]

end Squeezing.GraphEnergy
