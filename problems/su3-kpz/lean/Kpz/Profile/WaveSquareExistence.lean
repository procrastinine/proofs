import Kpz.Profile.WaveSquareDistribution

/-!
# A square law for arbitrary nonnegative lengths

Split the two prescribed lengths into equal small pieces on each edge.
A perturbation of rapidities, preserving the lengths, makes the labels
distinct. This yields the same limiting square law as any construction
with these lengths, including the one coupled to the physical clock.
-/

noncomputable section

open Matrix Filter Metric MeasureTheory Kpz.Profile.Scatter
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

open Square Square.Disk

variable {n : ℕ} [NeZero n] {δ t u v x : ℝ}

theorem pieces (n : ℕ) (a : ℝ) (ht : 0 ≤ t) (hd : 0 < δ) :
    ∃ A : List RowLabel, (∀ i ∈ A, i.v = a ∧ i.r ≤ δ) ∧ duration n id A = t := by
  rcases ht.eq_or_lt with rfl | ht
  · exact ⟨[],by simp,by simp [duration]⟩
  obtain ⟨k,hk⟩ := exists_nat_gt (((n:ℝ)+1)*t/δ^2)
  have hkp : 0 < (k:ℝ) := (by positivity : 0 < ((n:ℝ)+1)*t/δ^2).trans hk
  let r := Real.sqrt (((n:ℝ)+1)*t/k)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ δ := by
    unfold r
    rw [Real.sqrt_le_iff]
    exact ⟨hd.le,(div_le_iff₀ hkp).mpr (by
      rw [div_lt_iff₀ (by positivity)] at hk
      linarith)⟩
  let w : Fin 1 → ℝ := fun _ => r
  have hw (i : Fin 1) : 0 < w i := hr
  refine ⟨copies a hw (fun _ => k),fun i hi =>
    copies_labels hw (fun _ => hr') i hi, copies_duration hw ?_⟩
  simp only [Fin.sum_univ_one,w,r,Real.sq_sqrt (by positivity :
    0 ≤ ((n:ℝ)+1)*t/k),mul_div_cancel₀ _ hkp.ne']

theorem fitted (n : ℕ) [NeZero n] (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hd : 0 < δ) (hd' : δ ≤ 1) :
    ∃ P : Board n, P.Fits 0 1 t u δ := by
  obtain ⟨A,hA,hA'⟩ := pieces n 0 ht hd
  obtain ⟨B,hB,hB'⟩ := pieces n 1 hu hd
  have hw (i : RowLabel) (hi : i ∈ A ++ B) : i.r ≤ δ := by
    rcases List.mem_append.mp hi with ha | hb
    · exact (hA i ha).2
    · exact (hB i hb).2
  have hc : Regular (Measure.dirac ()) (fun _ _ => 1) := by
    refine ⟨fun _ _ => norm_one,fun _ => measurable_const,?_⟩
    intro r hr z
    simp
  obtain ⟨P,⟨h⟩⟩ := hc.places n A B (fun i hi => (hw i hi).trans hd') hd
  refine ⟨P,by rw [h.duration,h.left,hA'],by rw [h.duration,h.right,hB'],
    fun i => (h.width i).trans_le (hw _ (h.covers i)),?_,?_⟩
  · intro i hi
    have hs := List.mem_map_of_mem (f := h.original) hi
    rw [h.left] at hs
    rw [← (hA _ hs).1]
    exact h.rapidity _
  · intro i hi
    have hs := List.mem_map_of_mem (f := h.original) hi
    rw [h.right] at hs
    rw [← (hB _ hs).1]
    exact h.rapidity _

theorem Mesh.exists_of_lengths (n : ℕ) [NeZero n]
    (hl : 0 ≤ Clock.left v x) (hr : 0 ≤ Clock.right v x) : Nonempty (Mesh n v x) := by
  choose P hP using fun j : ℕ => fitted n hl hr (show 0 < 1 / ((j:ℝ)+1) by positivity)
    ((div_le_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) j]))
  exact ⟨P,hP⟩

theorem Mesh.coordinates (ht : 0 ≤ t) (hu : 0 ≤ u) :
    ∃ v x : ℝ, Clock.left v x = t ∧ Clock.right v x = u := by
  by_cases h : 0 < t+u
  · let v := (2/(t+u))^((3:ℝ)⁻¹)
    have hv : 0 < v := by unfold v; positivity
    have he : v^3 = 2/(t+u) := by
      simpa only [Nat.cast_ofNat] using Real.rpow_inv_natCast_pow
        (show 0 ≤ 2/(t+u) by positivity) (show (3:ℕ) ≠ 0 by decide)
    refine ⟨v,2*(t-u)/(v*(t+u)),?_⟩
    unfold Clock.left Clock.right
    rw [he]
    constructor <;> field_simp <;> ring
  · have ht' : t = 0 := by linarith
    have hu' : u = 0 := by linarith
    exact ⟨0,0,by simp [Clock.left,ht'],by simp [Clock.right,hu']⟩

theorem SquareLaw.exists_of_nonneg (n : ℕ) [NeZero n] (T : Bool → ℝ) (h : ∀ e, 0 ≤ T e) :
    ∃ ν : ProbabilityMeasure (Table n), SquareLaw T ν := by
  obtain ⟨v,x,hl,hr⟩ := Mesh.coordinates (h false) (h true)
  obtain ⟨m⟩ := Mesh.exists_of_lengths n ((h false).trans hl.symm.le) ((h true).trans hr.symm.le)
  obtain ⟨ν,hν,_⟩ := m.distribution
  have he : Mesh.length v x = T := by
    funext e
    cases e
    · exact hl
    · exact hr
  exact ⟨ν,he ▸ hν⟩

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
