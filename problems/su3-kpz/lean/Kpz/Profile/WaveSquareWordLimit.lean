import Kpz.Profile.WaveSquareWords

/-!
# Mixed moments of long products with small widths

The length and the limiting first-order argument of each mark
determine every limiting matrix moment. This remains true for all
partitions of the same length. At complex arguments a compact set
of directions gives uniform bounds at every even order.
-/

noncomputable section

open Matrix MeasureTheory Kpz.Profile.Scatter Kpz.Lax NormedSpace Filter Metric
open scoped Matrix.Norms.Operator Topology ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Word

open Square.Increments

variable {n m : ℕ} [NeZero n]

def limiting (n : ℕ) [NeZero n] (s : Fin m → Bool) (a : Fin m → ℂ) (T : ℝ) : Algebra n m :=
  exp (T • Square.Increments.generator (transfer n s (encode s a)))

theorem mixed {σ : ℕ → Type} [∀ j, Fintype (σ j)]
    {L : ∀ j, List (σ j)} {r : ∀ j, σ j → ℝ} {v : ∀ j, σ j → Fin m → ℂ}
    {T : ℝ} {a : Fin m → ℂ} (hl : ∀ j, (L j).Nodup)
    (ht : ∀ j, Square.Increments.elapsed (L j) (fun i => (r j i)^2) = T)
    (hc : ∀ U ∈ 𝓝 (a,(0:ℂ)), ∀ᶠ j in atTop, ∀ i ∈ L j, (v j i,(r j i:ℂ)) ∈ U)
    (s : Fin m → Bool) (x y : Cfg n m) :
    Tendsto (fun j => ∫ p, ∏ k,
        signed (s k) (network (L j) (r j) (v j) p k (x k) (y k)) ∂ArrayLaw n (σ j))
      atTop (𝓝 (limiting n s a T x y)) := by
  have he : Continuous (fun p : (Fin m → ℂ) × ℂ => (encode s p.1,p.2)) :=
    ((encode_continuous s).comp continuous_fst).prodMk continuous_snd
  have hu := (response n s).limit (a := encode s a) (v := fun j i => encode s (v j i))
    ht (fun U hU => hc _ ((he.tendsto (a,0)) hU))
  have hd : Continuous (fun M : Algebra n m => M x y) := continuous_id.matrix_elem x y
  simp_rw [fun j => moments (hl j) s (r j) (v j) x y]
  exact (hd.tendsto _).comp hu

private lemma passage_bound {ι : Type} {L : List ι} {r : ι → ℝ}
    {A : ι → Algebra n m} {C : ℝ}
    (h : ∀ i ∈ L, ‖A i‖ ≤ Real.exp (C*r i^2)) :
    ‖(L.map A).prod‖ ≤ Real.exp (C * Square.Increments.elapsed L (fun i => r i^2)) := by
  induction L with
  | nil => simp [Square.Increments.elapsed]
  | cons i L ih =>
    rw [List.map_cons,List.prod_cons,show Square.Increments.elapsed (i::L) (fun i => r i^2) =
      r i^2 + Square.Increments.elapsed L (fun i => r i^2) from rfl,mul_add,Real.exp_add]
    exact (norm_mul_le _ _).trans (mul_le_mul (h i (by simp))
      (ih fun j hj => h j (List.mem_cons_of_mem _ hj)) (norm_nonneg _) (Real.exp_pos _).le)

theorem mixed_bound (n : ℕ) [NeZero n] (s : Fin m → Bool) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι : Type} [Fintype ι] {L : List ι}, L.Nodup →
      ∀ r : ι → ℝ, (∀ i ∈ L, |r i| ≤ 1) →
      ∀ a : ι → Fin m → ℂ, (∀ i ∈ L, ∀ k, ‖a i k‖ ≤ B) →
      ∀ x y : Cfg n m,
        ‖∫ p, ∏ k, signed (s k) (network L r a p k (x k) (y k)) ∂ArrayLaw n ι‖ ≤
          Real.exp (C * Square.Increments.elapsed L (fun i => r i^2)) := by
  obtain ⟨C,hC,h⟩ := (response n s).bounded
    (isCompact_closedBall (0 : Fin m → ℂ) (max B 0))
  refine ⟨C,hC,?_⟩
  intro ι _ L hl r hr a ha x y
  rw [moments hl]
  apply (Matrix.norm_apply_le_linfty_opNorm _ x y).trans
  apply passage_bound
  intro i hi
  have hb : encode s (a i) ∈ closedBall 0 (max B 0) := by
    rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (le_max_right B 0)]
    intro k
    exact (norm_signed _ _).le.trans ((ha i hi k).trans (le_max_left _ _))
  simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using h _ hb (r i)
    (by simpa using hr i hi)

def paired (m : ℕ) (k : Fin (m+m)) := decide (m ≤ k.val)

lemma paired_product (m : ℕ) (z : ℂ) :
    (∏ k : Fin (m+m), signed (paired m k) z) = ((‖z‖^(2*m):ℝ):ℂ) := by
  rw [Fin.prod_univ_add]
  have h₁ (i : Fin m) : signed (paired m (Fin.castAdd m i)) z = z := by
    simp [paired,signed,i.isLt]
  have h₂ (i : Fin m) : signed (paired m (Fin.natAdd m i)) z = conj z := by
    simp [paired,signed]
  simp only [h₁,h₂,Finset.prod_const,Finset.card_univ,Fintype.card_fin,← mul_pow,
    Complex.mul_conj',pow_mul,Complex.ofReal_pow]

def single (L : List ι) (r : ι → ℝ) (a : ι → ℂ) (p : ι → Plane (Fin n)) :=
  (L.map fun i => patch (p i).val (r i * a i)).prod

theorem even_bound (n : ℕ) [NeZero n] (m : ℕ) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι : Type} [Fintype ι] {L : List ι}, L.Nodup →
      ∀ r : ι → ℝ, (∀ i ∈ L, |r i| ≤ 1) →
      ∀ a : ι → ℂ, (∀ i ∈ L, ‖a i‖ ≤ B) →
      ∀ i j : Fin n,
        (∫ p, ‖single L r a p i j‖^(2*m) ∂ArrayLaw n ι) ≤
          Real.exp (C * Square.Increments.elapsed L (fun i => r i^2)) := by
  obtain ⟨C,hC,h⟩ := mixed_bound n (paired m) B
  refine ⟨C,hC,?_⟩
  intro ι _ L hl r hr a ha i j
  have hb := h hl r hr (fun k _ => a k) (fun k hk _ => ha k hk) (fun _ => i) (fun _ => j)
  change ‖∫ p, ∏ k, signed (paired m k) (single L r a p i j) ∂ArrayLaw n ι‖ ≤ _ at hb
  simp_rw [paired_product] at hb
  rw [integral_complex_ofReal,Complex.norm_real,Real.norm_eq_abs] at hb
  exact (le_abs_self _).trans hb

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Word
