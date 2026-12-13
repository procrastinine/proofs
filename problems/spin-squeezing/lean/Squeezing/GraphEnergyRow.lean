module

public import Squeezing.GraphEnergySite

@[expose] public section

/-!
# Bounds for the commutator of two local fields

In the commutator of fields with coefficient rows u and v, the only
terms left are those at a common site. The resulting error is controlled
by the squared Euclidean lengths of the rows.
-/

noncomputable section
namespace Squeezing.GraphEnergy
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert
open scoped InnerProductSpace

open CollectiveTraces

variable {N : ℕ} {A B : Single} {x y : Mat N}

def row (A : Single) (u : Fin N → ℝ) : Op N := ∑ j, (u j:ℂ) • site A j

def off (T : Mat N) (i j : Fin N) : ℝ := if j = i then 0 else T i j

def rowSq (T : Mat N) (i : Fin N) : ℝ := ∑ j, (T i j)^2

theorem rowSq_nonneg (T : Mat N) (i : Fin N) : 0 ≤ rowSq T i :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem off_sq (T : Mat N) (i j : Fin N) : (off T i j)^2 ≤ (T i j)^2 := by
  by_cases h : j = i
  · simpa [off,h] using sq_nonneg (T i i)
  simp [off,h]

theorem row_split (A : Single) (T : Mat N) (i : Fin N) :
    row A (off T i) = row A (T i) - (T i i:ℂ) • site A i := by
  rw [eq_sub_iff_add_eq,row,row]
  have e : (T i i:ℂ) • site A i =
      ∑ j : Fin N, if j = i then (T i j:ℂ) • site A j else 0 := by simp
  rw [e,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : j = i <;> simp [h,off,zero_smul ℂ (site A i)]

theorem Axis.row_star (ha : Axis A) (u : Fin N → ℝ) : star (row A u) = row A u := by
  rw [row,star_sum Finset.univ (fun j => (u j:ℂ) • site A j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [star_smul (u j:ℂ) (site A j),ha.site_star,Complex.star_def,Complex.conj_ofReal]

theorem row_commute (A B : Single) (T : Mat N) (i : Fin N) :
    Commute (localOp A i) (row B (off T i)) := by
  apply Commute.sum_right
  intro j _
  by_cases h : i = j
  · rw [h]; simp [off,zero_smul ℂ (site B j)]
  exact commute_scale (commute_scale (site_commute A B i j h) (1/2:ℂ)) _

theorem row_commutator (A B : Single) (u v : Fin N → ℝ) :
    row A u * row B v - row B v * row A u =
      ∑ i, ((u i:ℂ)*(v i:ℂ)) • (site A i * site B i - site B i * site A i) := by
  unfold row
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · simp only [GibbsSymmetry.scalar_mul,GibbsSymmetry.mul_scalar,smul_smul,smul_sub]
    rw [mul_comm (v i:ℂ)]
  · intro j _ h
    exact sub_eq_zero.mpr (commute_scales (sites_commute A B h.symm) _ _).eq
  simp

theorem site_bracket_norm (ha : Axis A) (hb : Axis B) (i : Fin N) :
    ‖site A i * site B i - site B i * site A i‖ ≤ 1/2 := by
  have h (C D : Op N) (hc : ‖C‖ ≤ 1/2) (hd : ‖D‖ ≤ 1/2) :
      ‖C * D‖ ≤ 1/2 * (1/2) := (norm_mul_le _ _).trans
    (mul_le_mul hc hd (norm_nonneg _) (by norm_num))
  refine (norm_sub_le _ _).trans ?_
  linarith only [h _ _ (ha.site_norm i) (hb.site_norm i),
    h _ _ (hb.site_norm i) (ha.site_norm i)]

theorem off_commutator_norm (ha : Axis A) (hb : Axis B) (x y : Mat N) (i : Fin N) :
    ‖row A (off x i) * row B (off y i) - row B (off y i) * row A (off x i)‖ ≤
        (rowSq x i + rowSq y i)/4 := by
  rw [row_commutator,rowSq,rowSq,←Finset.sum_add_distrib,Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (site_bracket_norm ha hb j) (by positivity)).trans ?_
  nlinarith only [sq_nonneg (|off x i j|-|off y i j|),sq_abs (off x i j),
    sq_abs (off y i j),off_sq x i j,off_sq y i j]

end Squeezing.GraphEnergy
