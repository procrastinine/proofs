module

public import Squeezing.GraphEnergyMeanIsolated

@[expose] public section

/-!
# A greedy matching for the local entropy correction

Choose an off-diagonal pair with largest positive correlation on the
remaining sites. Removing both endpoints loses at most four times the
row budget times that correlation. The resulting pairs are disjoint,
so each new perturbation still starts with an isolated site.
-/

noncomputable section
namespace Squeezing.GraphEnergy.MeanField
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

open ProductEnergy
variable {N : ℕ} {S : Mat N} {a M u : ℝ} {i j : Fin N}
  {s : Finset (Fin N)} {f : Fin N → Fin N → ℝ}

/-- A hollow, nonnegative interaction on the bonds treated by matching. -/
structure Short (S : Mat N) (M : ℝ) : Prop where
  row_bound : Local S M
  positive : ∀ i j, 0 ≤ S i j
  hollow : ∀ i, S i i = 0

def pairSum (S : Mat N) (f : Fin N → Fin N → ℝ) (s : Finset (Fin N)) :=
  ∑ i ∈ s, ∑ j ∈ s, S i j * f i j

theorem Short.row (h : Short S M) (s : Finset (Fin N)) (i : Fin N) :
    ∑ j ∈ s, S i j ≤ M := by
  apply (Finset.sum_le_univ_sum_of_nonneg (h.positive i)).trans
  exact (Finset.sum_le_sum fun j _ => le_abs_self _).trans (h.row_bound.row i)

theorem Short.erase (h : Short S M) (hi : i ∈ s) (hu : 0 ≤ u)
    (hf : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i j ≤ u) :
    pairSum S f s ≤ pairSum S f (s.erase i) + 2*M*u := by
  have hh (i) (hi : i ∈ s) (j) (hj : j ∈ s) : S i j * f i j ≤ S i j * u := by
    rcases eq_or_ne i j with he|he
    · rw [he,h.hollow,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (hf i hi j hj he) (h.positive _ _)
  have hx : ∑ j ∈ s, S i j * f i j ≤ M*u := by
    apply (Finset.sum_le_sum fun j hj => hh i hi j hj).trans
    rw [←Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (h.row s i) hu
  have hy : ∑ j ∈ s.erase i, S j i * f j i ≤ M*u := by
    apply (Finset.sum_le_sum fun j hj => hh j (Finset.mem_of_mem_erase hj) i hi).trans
    rw [←Finset.sum_mul]
    apply mul_le_mul_of_nonneg_right _ hu
    exact (Finset.sum_congr rfl fun j _ => h.row_bound.symm.apply _ _).trans_le
      (h.row (s.erase i) i)
  have he : pairSum S f s = (∑ j ∈ s, S i j * f i j) +
      ((∑ j ∈ s.erase i, S j i * f j i) + pairSum S f (s.erase i)) := by
    rw [pairSum,←Finset.add_sum_erase s _ hi,pairSum,←Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ => (Finset.add_sum_erase s _ hi).symm
  linarith only [hx,hy,he]

theorem Short.choose_pair (h : Short S M) (hf : 0 < pairSum S f s) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧
      pairSum S f s ≤ pairSum S f ((s.erase i).erase j) + 4*M*f i j := by
  have hh : ∃ i ∈ s, ∃ j ∈ s, 0 < S i j * f i j := by
    by_contra! he
    exact hf.not_ge (Finset.sum_nonpos fun i hi => Finset.sum_nonpos fun j hj => he i hi j hj)
  obtain ⟨i,hi,j,hj,hp⟩ := hh
  have hn : i ≠ j := by
    rintro rfl
    rw [h.hollow,zero_mul] at hp
    exact lt_irrefl _ hp
  let m := (s ×ˢ s).filter fun p => p.1 ≠ p.2
  have hm : (i,j) ∈ m := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi,hj⟩,hn⟩
  obtain ⟨⟨k,l⟩,hk,hmax⟩ := m.exists_max_image (fun p => f p.1 p.2) ⟨_,hm⟩
  obtain ⟨hs,hkl⟩ := Finset.mem_filter.mp hk
  obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hs
  have htop (x) (hx : x ∈ s) (y) (hy : y ∈ s) (he : x ≠ y) : f x y ≤ f k l :=
    hmax (x,y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,he⟩)
  have ht := (pos_of_mul_pos_right hp (h.positive i j)).le.trans (htop i hi j hj hn)
  refine ⟨k,h₁,l,h₂,hkl,?_⟩
  have hx := h.erase h₁ ht htop
  have hy := h.erase (Finset.mem_erase.mpr ⟨hkl.symm,h₂⟩) ht
    (fun x hx y hy => htop x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
  linarith only [hx,hy]

variable {σ D : Op N} {A : Single}

theorem commute_fluct (σ : Op N) (a : ℝ) (A B : Single) {k : Fin N}
    (hi : k ≠ i) (hj : k ≠ j) : Commute (localOp B k) (fluct σ a A i j) :=
  (commute_centered (site_commute B A k i hi) _).mul_right
    (commute_centered (site_commute B A k j hj) _)

theorem add_bond_cost (d : Density σ) (a : ℝ) (ha : Axis A) (hM : 0 ≤ M)
    (h : i ≠ j) (hs : D.toLinearMap.IsSymmetric)
    (hd : ∀ B, Commute (localOp B i) D) :
    logZ (tilted σ a + (D+((4*M:ℝ):ℂ) • fluct σ a A i j)) (-1) ≤
      logZ (tilted σ a+D) (-1) + 2048*M^2 := by
  have hu : (tilted σ a + D).toLinearMap.IsSymmetric := (tilted_symm σ a).add hs
  have ht : (((4*M:ℝ):ℂ) • fluct σ a A i j).toLinearMap.IsSymmetric :=
    scalar_symmetric (fluct_symm σ a ha h) (4*M)
  have hh := quadratic_logZ (H:=tilted σ a+D) (T:=((4*M:ℝ):ℂ) • fluct σ a A i j) hu ht
  rw [←base_mean hu,mean_scale,base_mean hu,field_fluct σ a ha h hd,mul_zero,add_zero] at hh
  rw [←add_assoc]
  apply hh.trans
  have hx : ‖((4*M:ℝ):ℂ) • fluct σ a A i j‖ ≤ 4*M*4 := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ 4*M)]
    exact mul_le_mul_of_nonneg_left (fluct_norm d a ha i j) (by positivity)
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hx 2]

theorem Short.perturbation (h : Short S M) (hM : 0 ≤ M)
    (d : Density σ) (a : ℝ) (ha : Axis A) (s : Finset (Fin N)) :
    ∃ D : Op N, D.toLinearMap.IsSymmetric ∧
      (∀ i ∉ s, ∀ B, Commute (localOp B i) D) ∧
      pairSum S (covariance σ A) s ≤ mean σ D ∧
      logZ (tilted σ a+D) (-1) ≤ logZ (tilted σ a) (-1) + s.card*(2048*M^2) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases le_or_gt (pairSum S (covariance σ A) s) 0 with hc|hc
    · refine ⟨0,zero_symm _,fun _ _ _ => Commute.zero_right _,?_,?_⟩
      · rwa [mean_zero]
      rw [add_zero]
      exact le_add_of_nonneg_right (by positivity)
    obtain ⟨i,hi,j,hj,hij,ht⟩ := h.choose_pair hc
    let t := (s.erase i).erase j
    have hs : t ⊂ s :=
      Finset.ssubset_of_subset_of_ssubset (Finset.erase_subset _ _) (Finset.erase_ssubset hi)
    obtain ⟨D,hD,hl,he,hz⟩ := ih t hs
    refine ⟨D+((4*M:ℝ):ℂ) • fluct σ a A i j,
      hD.add (scalar_symmetric (fluct_symm σ a ha hij) _),?_,?_,?_⟩
    · intro k hk B
      exact (hl k (fun ht => hk (hs.1 ht)) B).add_right
        (commute_scale (commute_fluct σ a A B (by rintro rfl; contradiction)
          (by rintro rfl; contradiction)) _)
    · rw [mean_add,mean_scale,fluct_mean d]
      exact ht.trans (add_le_add_left he _)
    have hb := add_bond_cost d a ha hM hij hD (hl i (by simp [t]))
    have hh : (t.card:ℝ)+1 ≤ s.card := by exact_mod_cast (Finset.card_lt_card hs)
    linarith only [hz,hb,mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 2048*M^2)]

end Squeezing.GraphEnergy.MeanField
