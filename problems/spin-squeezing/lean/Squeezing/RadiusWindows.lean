module

public import Squeezing.RadiusEnergy

@[expose] public section

/-!
# Control of spin fields on intersections of averaging windows
-/

noncomputable section
namespace Squeezing.Radius
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Conjecture Exchange CollectiveTraces QuarticThermal
open scoped InnerProductSpace

variable {N : ℕ} {A B W : Mat N} {d F K Δ : ℝ} {S : Single}

variable {J : Mat N} {c : ℝ}

/-- A single commutator with the number in window `k` multiplies each
coefficient by the corresponding weight in that window. -/
def cut (A J : Mat N) (k : Fin N) : Mat N :=
  Matrix.of fun i j => A i j * J k j

/-- Summing the same multiplier twice over the windows. -/
def cuts (A J : Mat N) : Mat N :=
  Matrix.of fun i j => A i j * ∑ k, (J k j)^2

theorem Averages.id (ha : Averages A d) : Averages (1 : Mat N) 1 := by
  refine ⟨?_,?_,?_,?_,zero_le_one,le_rfl,?_⟩
  · intro i j
    rw [Matrix.one_apply]
    split <;> norm_num
  · simp [Matrix.one_apply]
  · simp [Matrix.one_apply]
  · intro i j
    rw [Matrix.one_apply]
    split <;> norm_num
  · exact ha.scale.trans (mul_le_mul_of_nonneg_left ha.bounded (by positivity))

theorem Averages.col_sq (ha : Averages A d) (j : Fin N) : ∑ k, A k j^2 ≤ d := by
  calc
    _ ≤ ∑ k, d * A k j := by
      apply Finset.sum_le_sum
      intro i _
      rw [sq]
      exact mul_le_mul_of_nonneg_right (ha.cap i j) (ha.nn i j)
    _ = _ := by rw [← Finset.mul_sum,ha.cols,mul_one]

theorem cut_nn (ha : Averages A d) (hj : Averages J c) (k i j : Fin N) :
    0 ≤ cut A J k i j := mul_nonneg (ha.nn i j) (hj.nn k j)

theorem cut_row (ha : Averages A d) (hj : Averages J c) (k i : Fin N) :
    ∑ j, cut A J k i j ≤ c := by
  calc
    _ ≤ ∑ j, A i j * c :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hj.cap k j) (ha.nn i j)
    _ = c := by rw [← Finset.sum_mul,ha.rows,one_mul]

theorem cut_col (ha : Averages A d) (hj : Averages J c) (j : Fin N) :
    ∑ p : Fin N × Fin N, cut A J p.1 p.2 j = 1 := by
  simp only [Fintype.sum_prod_type,cut,Matrix.of_apply,← Finset.sum_mul,ha.cols,
    one_mul,hj.cols]

theorem cut_total (ha : Averages A d) (hj : Averages J c) (hs : S = Y ∨ S = Z)
    (v : Space N) :
    ∑ k, mass (field (cut A J k) S) v ≤ c * expval (M N (N*d)) v := by
  have h := window_cap (fun p : Fin N × Fin N => cut A J p.1 p.2)
    (u:=c) (w:=1) ha.positive hj.positive (fun _ => cut_nn ha hj _ _)
    (fun _ => cut_row ha hj _ _) (fun j => (cut_col ha hj j).le)
    (fun _ j => mul_le_mul (ha.cap _ j) (hj.cap _ j) (hj.nn _ _) ha.positive) v
  simp only [Fintype.sum_prod_type,mul_one] at h
  have hn (U : Fin N → Fin N → Op N) : 0 ≤ ∑ k, ∑ i, ‖U k i v‖^2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hs with rfl | rfl
  · exact (le_add_of_nonneg_right (hn (fun k => field (cut A J k) Z)) |>.trans h)
      |>.trans' (le_add_of_nonneg_left (hn (fun k => count (cut A J k))))
  · exact (le_add_of_nonneg_left (add_nonneg (hn (fun k => count (cut A J k)))
      (hn (fun k => field (cut A J k) Y)))).trans h

theorem cuts_total (ha : Averages A d) (hj : Averages J c) (hs : S = Y ∨ S = Z)
    (v : Space N) :
    mass (field (cuts A J) S) v ≤ c^2 * expval (M N (N*d)) v := by
  have hc (i j : Fin N) : cuts A J i j ≤ A i j * c :=
    mul_le_mul_of_nonneg_left (hj.col_sq j) (ha.nn i j)
  have hr (i : Fin N) : ∑ j, cuts A J i j ≤ c := by
    refine (Finset.sum_le_sum fun j _ => hc i j).trans_eq ?_
    rw [← Finset.sum_mul,ha.rows,one_mul]
  have hv (j : Fin N) : ∑ i, cuts A J i j ≤ c := by
    refine (Finset.sum_le_sum fun i _ => hc i j).trans_eq ?_
    rw [← Finset.sum_mul,ha.cols,one_mul]
  have h := window_cap (fun i => cuts A J i) ha.positive hj.positive
    (fun i j => mul_nonneg (ha.nn i j) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    hr hv (fun i j => (hc i j).trans (mul_le_mul_of_nonneg_right (ha.cap i j) hj.positive)) v
  rw [sq]
  change mass (count (cuts A J)) v + mass (field (cuts A J) Y) v +
    mass (field (cuts A J) Z) v ≤ _ at h
  rcases hs with rfl | rfl <;> linarith only [h,mass_nn (count (cuts A J)) v,
    mass_nn (field (cuts A J) Z) v,mass_nn (field (cuts A J) Y) v]

theorem cut_sum (A J : Mat N) (S : Single) (i : Fin N) :
    ∑ k, field (cut (cut A J k) J k) S i = field (cuts A J) S i := by
  simp only [field,row,cut,cuts,Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [←scale_sum,←Complex.ofReal_sum,mul_assoc,←sq,←Finset.mul_sum]

end Squeezing.Radius
