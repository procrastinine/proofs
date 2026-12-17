import Kpz.ModeExclusion.PulseReadout
import Kpz.ModeExclusion.ScalarGradient
import Kpz.Experiment.CountingComplex

/-!
# Orthogonality for the mixed terms of the fourth moment

If a matrix is supported strictly before the last site of a martingale
difference, multiplying the difference by that matrix still gives
zero against every observable on the strict past.
-/
noncomputable section

open Matrix Finset Filter Topology Kpz.Rows Kpz.Setting Kpz.Lax Kpz.ThermalState
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Cut
open scoped Matrix.Norms.L2Operator InnerProductSpace
namespace Kpz.ModeExclusion.Quantum
variable {d L m : ℕ} [NeZero d] {x y z : Hs d} {K : ℝ}

open Kpz.CurrentBound Microscopic Kpz.Fibre
variable {b j : ℤ} {i k : ℕ} {X Y Z : Obs d L}


theorem last_project (h : Last j x) (b : ℤ) (L : ℕ) :
    Last j (emb b L (toMat b L x)) := by
  rw [emb_toMat]
  intro u hu
  by_cases hv : SuppIn (Iv b L) u
  · exact h u (by rw [EL,cproj_apply_pos _ hv] at hu;exact hu)
  rw [EL,cproj_apply_neg _ hv] at hu
  exact (hu rfl).elim

theorem last_inner (hx : x ∈ HL (Set.Iic (j-1))) (hy : Last j y) : ⟪x,y⟫_ℂ = 0 := by
  apply inner_eq_zero_of
  intro u
  by_contra! h
  have hu := (hy u h.2).1
  exact h.1 (hx _ (fun h' => by
    have hh := h' (Finsupp.mem_support_iff.mpr hu)
    simp only [Set.mem_Iic] at hh
    omega))

lemma prefix_of_past {k : ℕ} (hk : k ≤ L)
    (hx : emb b L X ∈ HL (Set.Iic (b+k-1))) :
    ∃ P : Obs d k, X = Experiment.padStar (by omega : 0+k ≤ L) b P := by
  refine ⟨toMat b k (emb b L X),?_⟩
  have h := project_left hk hx
  rw [EL_of_mem (emb_mem _ _)] at h
  rw [Experiment.padStar_apply,padL_apply,Int.ofNat_zero,add_zero,emb_toMat,←h,toMat_emb]

lemma strict_product (hk : k ≤ L)
    (hx : emb b L X ∈ HL (Set.Iic (b+k-1)))
    (hy : emb b L Y ∈ HL (Set.Iic (b+k-1)))
    (hz : emb b L Z ∈ HL (Set.Iic (b+k-1))) :
    emb b L (X * (Yᴴ * Z)) ∈ HL (Set.Iic (b+k-1)) := by
  obtain ⟨P,rfl⟩ := prefix_of_past hk hx
  obtain ⟨Q,rfl⟩ := prefix_of_past hk hy
  obtain ⟨R,rfl⟩ := prefix_of_past hk hz
  rw [←Matrix.star_eq_conjTranspose,←map_star,←map_mul,←map_mul,
    Experiment.padStar_apply,emb_padL (by omega),Int.ofNat_zero,add_zero]
  exact HL_mono (Iv_subset_Iic b k) (emb_mem _ _)

variable {F : ℕ → Obs d L} {m : ℕ}

lemma sum_earlier (h : ∀ i < m, Last i (emb b L (F i))) (hi : i ≤ k) (hi' : i ≤ m) :
    emb b L (∑ u ∈ range i, F u) ∈ HL (Set.Iic ((k:ℤ)-1)) := by
  rw [emb_sum]
  apply Submodule.sum_mem
  intro j hj
  have hji := mem_range.mp hj
  exact HL_mono (Set.Iic_subset_Iic.mpr (by omega)) (h j (by omega)).past

def beforeTerm (F : ℕ → Obs d L) (i : ℕ) := (∑ u ∈ range i, F u)ᴴ * F i

lemma before_lt (hb : b ≤ 0) (hm : (m:ℤ) ≤ b+L)
    (h : ∀ i < m, Last i (emb b L (F i))) (hi : i < k) (hk : k < m) :
    ⟪emb b L (beforeTerm F i),emb b L (beforeTerm F k)⟫_ℂ = 0 := by
  let A := ∑ u ∈ range i, F u
  let B := ∑ u ∈ range k, F u
  have hA : emb b L A ∈ HL (Set.Iic ((k:ℤ)-1)) := sum_earlier h hi.le (by omega)
  have hB : emb b L B ∈ HL (Set.Iic ((k:ℤ)-1)) := sum_earlier h le_rfl hk.le
  have hC : emb b L (F i) ∈ HL (Set.Iic ((k:ℤ)-1)) :=
    HL_mono (Set.Iic_subset_Iic.mpr (by omega)) (h i (by omega)).past
  have hE : (k:ℤ) = b+((k-b).toNat:ℤ) := by omega
  have hw : emb b L (B * (Aᴴ * F i)) ∈ HL (Set.Iic ((k:ℤ)-1)) := by
    rw [hE] at hA hB hC ⊢
    exact strict_product (by omega) hB hA hC
  have e := last_inner hw (h k hk)
  rw [inner_emb,conjTranspose_mul,Matrix.mul_assoc] at e
  exact (inner_emb b _ _).trans e

lemma before_orthogonal (hb : b ≤ 0) (hm : (m:ℤ) ≤ b+L)
    (h : ∀ i < m, Last i (emb b L (F i))) (hi : i < m) (hk : k < m) (hne : i ≠ k) :
    ⟪emb b L (beforeTerm F i),emb b L (beforeTerm F k)⟫_ℂ = 0 := by
  rcases lt_or_gt_of_ne hne with hx|hx
  · exact before_lt hb hm h hx hk
  rw [←inner_conj_symm,before_lt hb hm h hx hi,map_zero]

end Kpz.ModeExclusion.Quantum
