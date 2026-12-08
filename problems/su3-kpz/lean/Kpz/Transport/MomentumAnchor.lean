import Kpz.Transport.MomentumEarly

/-! Gauging a word by its rightmost occupied site. The creation and annihilation
parts of the finite-volume generator have bounds independent of the volume. -/
noncomputable section
open Matrix Real MeasureTheory Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace Kpz.Transport

open Kpz.Fibre Kpz.Setting
variable {d : ℕ} [NeZero d]

/-- The arbitrary value at the vacuum is immaterial, since the Liouvillian kills it. -/
def rightSite (w : Word d) : ℤ := if h : w ≠ 0 then Classical.choose (exists_rm h) else 0

lemma rightSite_of_rm {w : Word d} {i : ℤ} (hi : Rm i w) : rightSite w = i := by
  rw [rightSite,dif_pos hi.ne_zero]
  exact (Classical.choose_spec (exists_rm hi.ne_zero)).unique hi

lemma rm_rightSite {w : Word d} (hw : w ≠ 0) : Rm (rightSite w) w := by
  rw [rightSite,dif_pos hw]; exact Classical.choose_spec (exists_rm hw)

/-- The orthogonal block with fixed rightmost site. -/
def siteBlock (i : ℤ) : Hs d →L[ℂ] Hs d := cproj (Rm i)

lemma siteBlock_norm (i : ℤ) (v : Hs d) : ‖siteBlock i v‖ ≤ ‖v‖ := by
  apply norm_le_of_sums _ (norm_nonneg _)
  intro s
  apply le_trans _ (sum_le_norm_sq v s)
  apply Finset.sum_le_sum; intro w _
  classical simp only [siteBlock,cproj_apply]; split_ifs <;> simp

lemma block_own {i : ℤ} {w : Word d} (hw : Rm i w) : siteBlock i (ew w) = ew w := by
  classical
  apply ext_coef; intro v
  by_cases hv : v=w
  · subst v; exact cproj_apply_pos _ hw
  by_cases h : Rm i v
  · exact cproj_apply_pos _ h
  rw [siteBlock,cproj_apply_neg _ h,ew_apply]; simp [hv]

lemma block_other {i : ℤ} {w : Word d} (hw : ¬ Rm i w) : siteBlock i (ew w) = 0 := by
  classical
  apply ext_coef; intro v
  by_cases h : Rm i v
  · have hv : v ≠ w := fun he => hw (he ▸ h)
    rw [siteBlock,cproj_apply_pos _ h,ew_apply]; simp [hv]
  exact cproj_apply_neg _ h

private lemma block_in (i : ℤ) (v : Hs d) : siteBlock i v ∈ HL (Iic i) := by
  intro w hw
  exact cproj_apply_neg _ (fun h => hw h.2)

private lemma block_kills_below {i j : ℤ} (h : i < j) {v : Hs d} (hv : v ∈ HL (Iic i)) :
    siteBlock j v = 0 := by
  apply ext_coef; intro w
  by_cases hw : Rm j w
  · rw [siteBlock,cproj_apply_pos _ hw]
    exact hv w (fun hs => (not_le_of_gt h) (hw.mem_of_suppIn hs))
  exact cproj_apply_neg _ hw

private lemma bond_below (b : ℤ) (L : ℕ) (i X : ℤ) {v : Hs d} (hv : v ∈ HL (Iic i))
    (hX : X ≠ i) : (swapBond d).Kb b L X v ∈ HL (Iic i) := by
  rcases lt_or_gt_of_ne hX with h | h
  · apply HL_mono _ ((swapBond d).Kb_mem hv b L X)
    intro j hj; rcases hj with hj | hj
    · exact hj
    · rcases hj with rfl | h'; · exact h.le
      change j = X+1 at h'; change j ≤ i; omega
  · rw [(swapBond d).Kb_eq_zero hv b L (show X ∉ Iic i from not_le.mpr h)
      (show X+1 ∉ Iic i by change ¬X+1 ≤ i; omega)]
    exact zero_mem _

lemma generator_raises (b : ℤ) (L : ℕ) (i : ℤ) {v : Hs d} (hv : v ∈ HL (Iic i)) :
    KΛ b L v ∈ HL (Iic (i+1)) := by
  rw [(swapBond d).KΛ_apply]; apply Submodule.sum_mem; intro X _
  by_cases hX : X=i
  · subst X; apply HL_mono _ ((swapBond d).Kb_mem hv b L i)
    intro j hj; rcases hj with h | h
    · exact le_trans h (by omega : i ≤ i+1)
    rcases h with rfl | h
    · exact le_add_of_nonneg_right (by decide : (0:ℤ) ≤ 1)
    · exact le_of_eq h
  · exact HL_mono (Iic_subset_Iic.mpr (by omega)) (bond_below b L i X hv hX)

private lemma raised_bound (b : ℤ) (L : ℕ) (i : ℤ) (v : Hs d) (hv : v ∈ HL (Iic i)) :
    ‖siteBlock (i+1) (KΛ b L v)‖ ≤ 2*‖v‖ := by
  rw [(swapBond d).KΛ_apply,map_sum]
  classical
  by_cases hi : i ∈ Finset.Ico b (b+L)
  · rw [Finset.sum_eq_single_of_mem i hi (fun X _ hX =>
         block_kills_below (by omega : i < i+1) (bond_below b L i X hv hX))]
    exact (siteBlock_norm _ _).trans (norm_Kb_le _ _ _ _)
  · rw [Finset.sum_eq_zero (fun X hX => block_kills_below (by omega : i < i+1)
      (bond_below b L i X hv (fun h => hi (h ▸ hX)))),norm_zero]
    positivity

/-- Plancherel for finitely many disjoint blocks of word coordinates. -/
private lemma orthogonal_sum (s : Finset ℤ) (f : ℤ → Hs d)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪f i,f j⟫_ℂ = 0) :
    ‖∑ i ∈ s,f i‖^2 = ∑ i ∈ s,‖f i‖^2 := by
  classical
  rw [norm_sq_eq_re_inner (𝕜:=ℂ)]
  simp only [sum_inner,inner_sum,map_sum]
  apply Finset.sum_congr rfl; intro i hi
  rw [Finset.sum_eq_single_of_mem i hi (fun j hj hji => by rw [h _ hj _ hi hji]; simp)]
  exact norm_sq_eq_re_inner (𝕜:=ℂ) _ |>.symm

private lemma block_orth {i j : ℤ} (h : i ≠ j) (u v : Hs d) :
    ⟪siteBlock i u,siteBlock j v⟫_ℂ = 0 := by
  apply inner_eq_zero_of; intro w
  by_cases hw : Rm i w
  · exact Or.inr (cproj_apply_neg _ fun h' => h (hw.unique h'))
  · exact Or.inl (cproj_apply_neg _ hw)

private lemma block_bessel (s : Finset ℤ) (v : Hs d) :
    ∑ i ∈ s, ‖siteBlock i v‖^2 ≤ ‖v‖^2 := by
  classical
  rw [← orthogonal_sum s (fun i => siteBlock i v) (fun _ _ _ _ h => block_orth h _ _)]
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply norm_le_of_sums _ (norm_nonneg _); intro t
  apply le_trans _ (sum_le_norm_sq v t)
  apply Finset.sum_le_sum; intro w _
  simp only [lp.coeFn_sum, Finset.sum_apply,siteBlock]
  by_cases hw : ∃ i ∈ s, Rm i w
  · obtain ⟨i,hi,hwi⟩ := hw
    rw [Finset.sum_eq_single_of_mem i hi (fun j hj h => cproj_apply_neg v fun (hwj : Rm j w) => h (hwj.unique hwi)),
      cproj_apply_pos _ hwi]
  · rw [Finset.sum_eq_zero (fun j hj => cproj_apply_neg v fun (h : Rm j w) => hw ⟨j,hj,h⟩),norm_zero,zero_pow (by decide)]
    positivity

/-- Raising part of a finite-volume Liouvillian with respect to the rightmost site. -/
def raisePart (b : ℤ) (L : ℕ) : Hs d →L[ℂ] Hs d :=
  ∑ i ∈ Finset.Ico b (b+L), siteBlock (i+1)*KΛ b L*siteBlock i

theorem raisePart_norm (b : ℤ) (L : ℕ) : ‖raisePart (d:=d) b L‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num); intro v
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp
  simp only [raisePart,ContinuousLinearMap.sum_apply,ContinuousLinearMap.mul_apply]
  rw [orthogonal_sum _ _ (fun i _ j _ hij => block_orth (by omega) _ _)]
  have H := Finset.sum_le_sum (s:=Finset.Ico b (b+L)) fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (raised_bound b L i (siteBlock i v) (block_in i v)) 2
  simp only [mul_pow] at H ⊢
  rw [← Finset.mul_sum] at H
  exact H.trans (mul_le_mul_of_nonneg_left (block_bessel _ v) (by norm_num))

end Kpz.Transport
