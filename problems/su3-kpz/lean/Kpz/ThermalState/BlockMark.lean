import Kpz.ThermalState.BlockDomination

/-!
# Control of a marked interval

A finite product bounds all its substrings uniformly, including when
padded by arbitrarily many identities. This makes the contribution
of the first marked block summable in each of its two margins.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState.Block
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
variable {d n : ℕ} [NeZero d]

variable (η : Bond d) (β : ℝ) (S : Scale (Z η β)) {x : Word d}

theorem norm_total (hx : Stops x n) (j m : ℕ) :
    ‖total η β S (skip x j) 0 m‖ ≤
      ((law η β S).c + (law η β S).K) * substringBound x n := by
  rw [total, norm_mul, Complex.norm_of_nonneg ((law η β S).upos _).le]
  exact mul_le_mul ((law η β S).upper _)
    ((norm_gibbs_le _ _ _ (η.HZ_conjTranspose _ _)).trans (norm_substring hx j m))
    (norm_nonneg _) (add_nonneg (law η β S).cpos.le (law η β S).bound)

theorem norm_part (hx : Stops x n) (l j : ℕ) :
    ‖part η β S x l (l+j)‖ ≤ (law η β S).w (l+j) * wordBound x n := by
  rw [part, norm_mul, Complex.norm_of_nonneg ((law η β S).wpos _).le]
  exact mul_le_mul_of_nonneg_left ((average_norm _ _ _ _ _).trans (norm_word hx l j))
    ((law η β S).wpos _).le

/-- A single bound on products including an arbitrary terminal piece. -/
def markBound (L : Law) (x : Word d) (n : ℕ) :=
  wordBound x n * ((L.c + L.K) * substringBound x n)

omit [NeZero d] in
theorem markBound_nonneg (L : Law) (x : Word d) (n : ℕ) : 0 ≤ markBound L x n :=
  mul_nonneg (wordBound_nonneg _ _) (mul_nonneg (add_nonneg L.cpos.le L.bound)
    (zero_le_one.trans (one_le_substringBound _ _)))

theorem norm_mark_term (hx : Stops x n) (l j m : ℕ) :
    ‖part η β S x l (l+j) * total η β S (skip x (j+1)) 0 m‖ ≤
      (law η β S).w (l+j) * markBound (law η β S) x n := by
  rw [norm_mul, markBound, ← mul_assoc]
  exact mul_le_mul (norm_part η β S hx l j) (norm_total η β S hx (j+1) m)
    (norm_nonneg _) (mul_nonneg ((law η β S).wpos _).le (wordBound_nonneg _ _))

theorem norm_marked (hx : Stops x n) (l m : ℕ) :
    ‖marked η β S x l m‖ ≤ (law η β S).survival l * markBound (law η β S) x n := by
  have he := (law η β S).survival_mass l
  refine (norm_sum_le_of_le (range (m+1)) (fun j _ => norm_mark_term η β S hx l j (m-j))).trans ?_
  rw [← Finset.sum_mul, ← he.tsum_eq]
  exact mul_le_mul_of_nonneg_right
    (he.summable.sum_le_tsum _ (fun _ _ => ((law η β S).wpos _).le))
    (markBound_nonneg _ _ _)

theorem marked_limit (hx : Stops x n) (l : ℕ) {F : ℕ → ℂ}
    (hF : ∀ j, Tendsto (total η β S (skip x (j+1)) 0) atTop (𝓝 (F j))) :
    Summable (fun j => part η β S x l (l+j) * F j) ∧
    Tendsto (marked η β S x l) atTop (𝓝 (∑' j, part η β S x l (l+j) * F j)) := by
  refine dominated_triangle (f := fun m j => part η β S x l (l+j) *
    total η β S (skip x (j+1)) 0 (m-j))
    (((law η β S).survival_mass l).summable.mul_right (markBound (law η β S) x n))
    (fun _ => mul_nonneg ((law η β S).wpos _).le (markBound_nonneg _ _ _))
    (fun m j _ => norm_mark_term η β S hx l j (m-j)) ?_
  exact fun j => ((hF j).comp (tendsto_sub_atTop_nat j)).const_mul _

end Kpz.ThermalState.Block
