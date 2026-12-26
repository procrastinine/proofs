import Kpz.YangianCorrected.LinearPencil
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Seminorm
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Interpolation of a polynomial from distant nodes

If the coefficients of an operator polynomial decrease geometrically at a
scale much larger than R, its values on the disc of radius R are combinations
of the values at h nodes in this disc, with bounded weights. The remainder is
of order h in the ratio of R to that scale, however large the degree is.
-/

noncomputable section
namespace Kpz.Yangian.Corrected.Pencil
open Finset

/-- The interpolation weight of node k at the point z. -/
def weight (x : ℕ → ℂ) (h k : ℕ) (z : ℂ) : ℂ := (Lagrange.basis (range h) x k).eval z

theorem weight_moment {x : ℕ → ℂ} (hx : Function.Injective x) {h m : ℕ} (hm : m < h) (z : ℂ) :
    ∑ k ∈ range h, weight x h k z * x k^m = z^m := by
  have h₁ := Lagrange.eq_interpolate (s:=range h) (v:=x) (f:=(Polynomial.X:Polynomial ℂ)^m)
    (hx.injOn) (by rw [Polynomial.degree_X_pow,card_range]; exact_mod_cast hm)
  have h₂ := congrArg (Polynomial.eval z) h₁
  rw [Lagrange.interpolate_apply,Polynomial.eval_finsetSum] at h₂
  simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X] at h₂
  rw [h₂]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem weight_bound (x : ℕ → ℂ) (h : ℕ) (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ‖z‖ ≤ r → ∑ k ∈ range h, ‖weight x h k z‖ ≤ C := by
  have hc : Continuous fun z : ℂ => ∑ k ∈ range h, ‖weight x h k z‖ :=
    continuous_finsetSum _ fun k _ => (Polynomial.continuous _).norm
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:ℂ) r).bddAbove_image hc.continuousOn
  refine ⟨max C 1,by positivity,fun z hz => le_max_of_le_left (hC ⟨z,?_,rfl⟩)⟩
  rwa [mem_closedBall_zero_iff]

theorem tail_le {q : ℝ} (hq : 0 ≤ q) (hs : q ≤ 1/2) (h m : ℕ) :
    ∑ j ∈ (range m).filter (h ≤ ·), q^j ≤ 2*q^h := by
  have hg : ∑ j ∈ (range m).filter (h ≤ ·), q^j ≤ ∑ j ∈ Ico h m, q^j :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun j hj => by rw [mem_filter,mem_range] at hj; exact mem_Ico.mpr ⟨hj.2,hj.1⟩)
      (fun _ _ _ => by positivity)
  refine hg.trans ?_
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [pow_add]
  rw [← Finset.mul_sum,mul_comm 2]
  gcongr
  have hq₁ : q < 1 := by linarith
  calc ∑ j ∈ range (m-h), q^j ≤ ∑' j, q^j :=
        (summable_geometric_of_lt_one hq hq₁).sum_le_tsum _ fun _ _ => by positivity
    _ = (1-q)⁻¹ := tsum_geometric_of_lt_one hq hq₁
    _ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]
        linarith

/-- Values on a disc from h values in it, up to order h in the ratio of the scales. -/
theorem interpolation {x : ℕ → ℂ} (hx : Function.Injective x) (h : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (hb : ∀ k < h, ‖x k‖ ≤ ρ) : ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [AddCommGroup V] [Module ℂ V]
    (p : Seminorm ℂ V) (E : ℕ → V) (m : ℕ) (R B δ : ℝ) (z : ℂ), 0 ≤ R → 0 ≤ δ → 0 ≤ B →
    ρ*R*δ ≤ 1/2 → ‖z‖ ≤ ρ → (∀ n, p (E n) ≤ B*δ^n) →
    p (value E m (R*z) - ∑ k ∈ range h, weight x h k z • value E m (R*x k)) ≤
      C*(B*(ρ*R*δ)^h) := by
  obtain ⟨D,hD,hw⟩ := weight_bound x h ρ
  refine ⟨2*(1+D),by positivity,fun V _ _ p E m R B δ z hR hδ hB hs hz hE => ?_⟩
  let b (j : ℕ) : ℂ := (R*z)^j - ∑ k ∈ range h, weight x h k z*(R*x k)^j
  have hb₀ (j : ℕ) (hj : j < h) : b j = 0 := by
    simp only [b,mul_pow]
    rw [sub_eq_zero,← weight_moment hx hj z,Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hb₁ (j : ℕ) : ‖b j‖ ≤ (1+D)*(ρ*R)^j := by
    have hn (y : ℂ) (hy : ‖y‖ ≤ ρ) : ‖((R:ℂ)*y)^j‖ ≤ (ρ*R)^j := by
      rw [norm_pow,norm_mul,Complex.norm_real,Real.norm_of_nonneg hR,mul_comm]
      gcongr
    refine (norm_sub_le _ _).trans ?_
    rw [add_mul,one_mul]
    refine add_le_add (hn z hz) ((norm_sum_le _ _).trans ?_)
    refine (Finset.sum_le_sum fun k hk => ?_).trans
      (b:=∑ k ∈ range h, ‖weight x h k z‖*(ρ*R)^j) ?_
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hn _ (hb k (mem_range.mp hk))) (norm_nonneg _)
    · rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hw z hz) (by positivity)
  have he : value E m (R*z) - ∑ k ∈ range h, weight x h k z • value E m (R*x k) =
      ∑ j ∈ (range (m+1)).filter (h ≤ ·), b j • E j := by
    rw [Finset.sum_filter_of_ne]
    · simp only [value,b,sub_smul,Finset.sum_sub_distrib,Finset.smul_sum,Finset.sum_smul,smul_smul]
      rw [Finset.sum_comm]
    · intro j _ hj
      by_contra hc
      exact hj (by rw [hb₀ j (not_le.mp hc),zero_smul])
  rw [he]
  refine (map_sum_le_sum p _ _).trans ((Finset.sum_le_sum fun j _ => ?_).trans
    (b:=∑ j ∈ (range (m+1)).filter (h ≤ ·), (1+D)*B*(ρ*R*δ)^j) ?_)
  · rw [map_smul_eq_mul]
    calc ‖b j‖*p (E j) ≤ ((1+D)*(ρ*R)^j)*(B*δ^j) := by
          gcongr
          · exact hb₁ j
          · exact hE j
      _ = (1+D)*B*(ρ*R*δ)^j := by rw [mul_pow (ρ*R) δ]; ring
  · rw [← Finset.mul_sum]
    calc _ ≤ (1+D)*B*(2*(ρ*R*δ)^h) :=
          mul_le_mul_of_nonneg_left (tail_le (by positivity) hs _ _) (by positivity)
      _ = _ := by ring

/-- The nodes on the imaginary axis at unit distance. -/
def node (k : ℕ) : ℂ := -((k:ℂ)*Complex.I)

theorem node_injective : Function.Injective node := by
  intro a b h
  simpa [node,Complex.I_ne_zero] using h

theorem norm_node (k : ℕ) : ‖node k‖ = k := by simp [node]

end Kpz.Yangian.Corrected.Pencil
