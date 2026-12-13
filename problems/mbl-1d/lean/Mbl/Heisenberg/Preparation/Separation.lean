module

public import Mbl.Heisenberg.Preparation.Frame

/-!
# Spectral comparison across a gap
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Matrix Mbl.Memory
open scoped Matrix.Norms.L2Operator

namespace Spectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Mat ι} {e : ι → ℝ} {s t : Finset ι} {δ r : ℝ}

/-- The gap is only required across the boundary of s. Eigenvalues
inside s may have arbitrary multiplicity. -/
def Separated (e : ι → ℝ) (s : Finset ι) (δ : ℝ) :=
  ∀ i ∈ s, ∀ j ∉ s, δ ≤ |e i - e j|

/-- Indices of eigenvalues of g within δ/2 of the selected energies. -/
def near (e : ι → ℝ) (s : Finset ι) (δ : ℝ) (g : ι → ℝ) : Finset ι :=
  univ.filter fun j => ∃ i ∈ s, |e i - g j| < δ/2

omit [DecidableEq ι] in
lemma mem_near {g : ι → ℝ} {j : ι} :
    j ∈ near e s δ g ↔ ∃ i ∈ s, |e i-g j| < δ/2 := by simp [near]

omit [Fintype ι] [DecidableEq ι] in
lemma Separated.cross (h : Separated e s δ) (i j : ι) (hij : ¬ (i ∈ s ↔ j ∈ s)) :
    δ ≤ |e i-e j| := by
  by_cases hi : i ∈ s
  · exact h i hi j (fun hj => hij (iff_of_true hi hj))
  rw [abs_sub_comm]
  exact h j (by by_contra hn; exact hij (iff_of_false hi hn)) i hi

lemma Separated.near_gap (h : Separated e s δ) (g : ι → ℝ) (i j : ι)
    (hij : ¬ (i ∈ s ↔ j ∈ near e s δ g)) : δ/2 ≤ |e i-g j| := by
  by_cases hi : i ∈ s
  · refine le_of_not_gt fun h' => hij (iff_of_true hi ?_)
    exact mem_near.mpr ⟨i,hi,h'⟩
  obtain ⟨k,hk,he⟩ := mem_near.mp (by
    by_contra hj
    exact hij (iff_of_false hi hj))
  linarith [h k hk i hi,abs_sub_le (e k) (g j) (e i),abs_sub_comm (g j) (e i)]

namespace Frame

variable (f : Frame A) (g : Frame B)

lemma projection_distance :
    ‖f.projection s - g.projection t‖ =
      ‖select s * (star f.U * g.U) - (star f.U * g.U) * select t‖ := by
  have h : star f.U * (f.projection s - g.projection t) * g.U =
      select s * (star f.U * g.U) - (star f.U * g.U) * select t := by
    simp only [projection,coords,star_star,sub_mul,mul_sub]
    rw [← Matrix.mul_assoc (star f.U) (f.U * _),← Matrix.mul_assoc (star f.U) f.U,
      (Unitary.mem_iff.mp f.unit).1,one_mul]
    simp only [Matrix.mul_assoc,(Unitary.mem_iff.mp g.unit).1,mul_one]
  rw [← h,CStarRing.norm_mul_mem_unitary _ g.unit,
    CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem f.unit)]

lemma projection_le (hδ : 0 < δ)
    (hs : ∀ i j, ¬ (i ∈ s ↔ j ∈ t) → δ ≤ |f.E i-g.E j|) :
    ‖f.projection s - g.projection t‖ ≤ dim ι * (‖A-B‖ / δ) := by
  rw [projection_distance]
  refine norm_le_entries (by positivity) fun i j => ?_
  rw [Matrix.sub_apply, select,select,diagonal_mul,mul_diagonal]
  by_cases h : i ∈ s ↔ j ∈ t
  · simp only [h]
    split <;> simp <;> positivity
  have hh : ‖(star f.U * g.U) i j‖ ≤ ‖A-B‖ / δ :=
    (le_div_iff₀' hδ).mpr ((mul_le_mul_of_nonneg_right (hs i j h) (norm_nonneg _)).trans (f.cross g i j))
  by_cases hi : i ∈ s
  · have hj : j ∉ t := fun h' => h (iff_of_true hi h')
    simpa [hi,hj]
  · have hj : j ∈ t := by by_contra hn; exact h (iff_of_false hi hn)
    simpa [hi,hj]

lemma projection_near (hδ : 0 < δ) (hs : Separated f.E s δ) :
    ‖f.projection s - g.projection (near f.E s δ g.E)‖ ≤ 2 * dim ι * ‖A-B‖ / δ :=
  (f.projection_le g (half_pos hδ) (hs.near_gap _)).trans_eq (by ring)

lemma card_eq_of_close (hd : dim ι * ‖f.projection s - g.projection t‖ < 1) :
    s.card = t.card := by
  have he := lt_of_le_of_lt (trace_le _) hd
  rw [trace_sub,f.projection_trace,g.projection_trace,← Complex.ofReal_natCast,
    ← Complex.ofReal_natCast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_lt] at he
  have h₁ : (s.card:ℝ) < t.card + 1 := by linarith
  have h₂ : (t.card:ℝ) < s.card + 1 := by linarith
  exact le_antisymm (Nat.lt_succ_iff.mp (by exact_mod_cast h₁))
    (Nat.lt_succ_iff.mp (by exact_mod_cast h₂))

end Frame

lemma projection_standard (e : ι → ℝ) (s : Finset ι) :
    (Frame.standard e).projection s = select s := by simp [Frame.projection,Frame.standard,coords]

lemma projection_near (g : Frame A) (hδ : 0 < δ) (hs : Separated e s δ) :
    ‖g.projection (near e s δ g.E) - select s‖ ≤ 2 * dim ι * ‖A-realDiag e‖ / δ := by
  have hh := (Frame.standard e).projection_near g hδ (s := s) hs
  rw [projection_standard,norm_sub_rev (realDiag e),norm_sub_rev (select s)] at hh
  exact hh

end Spectral

end Mbl.Heisenberg
