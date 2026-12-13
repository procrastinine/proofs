import Kpz.Profile.ScatterStripDegree
import Kpz.Profile.ScatterPairMetric

/-!
# Possible poles of the exchange

The content of the final nonzero component of an extremal vector
is integral. Consequently a list of at most 2(s+d)+1 nonzero
integers suffices for the spectrum of the total spin.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Module Finset Kpz.CurrentBound

namespace Kpz.Profile.Scatter

open scoped Classical in
def poles (d s : ℕ) : Finset ℝ :=
  ((range (2*(s+d)+1)).image fun j : ℕ => (j:ℝ) - (s+d:ℕ)).erase 0

lemma poles_card (d s : ℕ) : (poles d s).card ≤ 2*(s+d)+1 := by
  classical
  unfold poles
  exact (card_le_card (erase_subset _ _)).trans (card_image_le.trans_eq (card_range _))

lemma poles_gap {d s : ℕ} {r : ℝ} (h : r ∈ poles d s) : 1 ≤ |r| := by
  classical
  obtain ⟨hn,h⟩ := mem_erase.mp h
  obtain ⟨j,_,rfl⟩ := mem_image.mp h
  rcases lt_trichotomy j (s+d) with h|h|h
  · have h' : (j:ℝ) + 1 ≤ (s+d:ℕ) := by exact_mod_cast h
    exact le_trans (by linarith) (neg_le_abs _)
  · exact (hn (by rw [h,sub_self])).elim
  have h' : ((s+d:ℕ):ℝ) + 1 ≤ j := by exact_mod_cast h
  exact le_trans (by linarith) (le_abs_self _)

lemma poles_mem {d s : ℕ} {r : ℝ} (hr : 1 ≤ |r|) (h : |r| ≤ (s+d:ℕ))
    (hi : ∃ n : ℤ, r = n) : r ∈ poles d s := by
  classical
  obtain ⟨n,rfl⟩ := hi
  refine mem_erase.mpr ⟨abs_pos.mp (by linarith), mem_image.mpr ?_⟩
  obtain ⟨hlo,hhi⟩ := abs_le.mp h
  have hl : -((s+d:ℕ):ℤ) ≤ n := by exact_mod_cast hlo
  have hh : n ≤ ((s+d:ℕ):ℤ) := by exact_mod_cast hhi
  refine ⟨(n+(s+d:ℕ)).toNat, mem_range.mpr (by omega), ?_⟩
  have he : (((n+(s+d:ℕ)).toNat : ℤ) - (s+d:ℕ)) = n := by omega
  exact_mod_cast he

namespace RectangleModule

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {d a s : ℕ} [NeZero d]
  (R : RectangleModule ι d a s)

lemma pair_content_integral (ha : a < d)
    {z : ℂ} (hz : End.HasEigenvalue (flatten R.pairAction).mulVecLin z) :
    (∃ n : ℤ, z.re = n) ∧ -(d:ℝ) ≤ z.re ∧ z.re ≤ 2*s := by
  obtain ⟨v,hv,hv₀,b,h⟩ := highest_exists (total_bracket R.pair_bracket)
    (R.pair_eigenspace_stable z) hz
  obtain ⟨p,hp,hlast⟩ := final_component hv₀
  have hw := R.leadingTest_spec (h.component hlast) hp
  obtain ⟨n,hn⟩ := hw.integral p
  obtain ⟨hl,hu⟩ := hw.range ha p
  have he : flatten R.pairAction *ᵥ v = z • v := End.mem_eigenspace_iff.mp hv
  have h₀ := h.content hlast
  rw [he, map_smul] at h₀
  have h₁ : z = removedWeight b p p - p.val := (smul_left_injective ℂ hp) h₀
  rw [h₁, Complex.sub_re, Complex.natCast_re]
  refine ⟨⟨n-p.val, by rw [Int.cast_sub, Int.cast_natCast]; exact congrArg (· - (p.val:ℝ)) hn⟩,
    ?_, ?_⟩
  · have hp' : (p.val:ℝ) < d := by exact_mod_cast p.isLt
    have h' : 0 ≤ level a s p := by unfold level; split <;> positivity
    linarith
  · have h' : level a s p ≤ s := by unfold level; split <;> simp
    linarith [Nat.cast_nonneg (α := ℝ) p.val]

lemma total_poles (ha₀ : 1 ≤ a) (ha : a < d) (hv : R.totalSpin.IsHermitian)
    (i : (ι × ι) × Fin d) : hv.eigenvalues i ∈ poles d s := by
  let v := (hv.eigenvectorBasis i).ofLp
  let r := hv.eigenvalues i
  have hn : v ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.mpr (hv.eigenvectorBasis.orthonormal.ne_zero i)
  have he : R.totalSpin *ᵥ v = (r:ℂ) • v := by
    rw [Complex.coe_smul]; exact hv.mulVec_eigenvectorBasis i
  rw [totalSpin, R.pairZ_eq, map_sub, map_smul, map_one, sub_mulVec, smul_mulVec,
    one_mulVec, sub_eq_iff_eq_add, ← add_smul] at he
  have hz : End.HasEigenvalue (flatten R.pairAction).mulVecLin ((r:ℂ) + (s-a:ℂ)) :=
    End.hasEigenvalue_of_hasEigenvector (x := v)
      (End.hasEigenvector_iff.mpr ⟨End.mem_eigenspace_iff.mpr he, hn⟩)
  have hg := R.pair_content_gap ha₀ ha hz
  have h := R.pair_content_integral ha hz
  simp only [Complex.add_re, Complex.ofReal_re, Complex.sub_re, Complex.natCast_re,
    add_sub_cancel_right] at hg h
  obtain ⟨⟨n,hn'⟩,hl,hu⟩ := h
  refine poles_mem hg ?_ ⟨n-(s-a:ℤ), ?_⟩
  · rw [Nat.cast_add, abs_le]
    have ha' : (a:ℝ) < d := by exact_mod_cast ha
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) a]
  · push_cast
    linarith

end RectangleModule
end Kpz.Profile.Scatter
