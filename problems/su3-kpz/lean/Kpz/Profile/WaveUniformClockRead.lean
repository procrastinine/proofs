import Kpz.Profile.WaveUniformReadings
import Kpz.Profile.WaveUniformSizeStep

/-!
# Comparing the full clock with prescribed translation times

Each original rapidity is replaced by a nearby distinct rapidity
to make the exchange map well defined. The accumulated error is
bounded by the sum of translation times times the mesh. The bound
is uniform in the angle.
-/

noncomputable section

open Real MeasureTheory Set Kpz.Profile.Scatter

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

variable {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω} {F : Ω → ℝ × ℝ → ℂ}
  {n : ℕ} {R b δ : ℝ} {J : List (ℝ × ℝ)} {A : List RowLabel}

def measured (J : List (ℝ × ℝ)) (b R θ : ℝ) :=
  prescribed J (fun v => clockDensity R θ (v-b))

def total (J : List (ℝ × ℝ)) := prescribed J (fun _ => 1)

lemma Readings.total_eq (h : Readings D F n J δ A) : duration n id A = total J := by
  rw [← reading_one,h.cost,total]

lemma total_nonneg (h : ∀ u ∈ J, 0 ≤ u.2) : 0 ≤ total J := by
  apply List.sum_nonneg
  simp only [List.mem_map,forall_exists_index,and_imp,mul_one]
  rintro _ _ hi rfl
  exact h _ hi

lemma measured_nonneg (h : ∀ u ∈ J, 0 ≤ u.2) (b R θ : ℝ) : 0 ≤ measured J b R θ := by
  apply List.sum_nonneg
  simp only [List.mem_map,forall_exists_index,and_imp]
  rintro _ _ hi rfl
  exact mul_nonneg (h _ hi) (sq_nonneg _)

def Confined (J : List (ℝ × ℝ)) (b R : ℝ) := ∀ u ∈ J, 0 ≤ u.2 ∧ |(u.1-b)*R| ≤ 1/4

lemma Readings.support (h : Readings D F n J δ A) (hc : Confined J b R)
    {i : RowLabel} (hi : i ∈ A) : i.r ≤ δ ∧ |(i.v-b)*R| ≤ 1/4 := by
  obtain ⟨hw,u,hu,he⟩ := h.narrow i hi
  exact ⟨hw,by rw [he]; exact (hc _ hu).2⟩

variable [NeZero n] {P : Board n} {B : List RowLabel} {K : List (ℝ × ℝ)}

namespace Places

def Aligned (h : Places D.ν F P A B δ) (b R : ℝ) :=
  ∀ i, (P.s i).r ≤ δ ∧ |((h.original i).v-b)*R| ≤ 1/4

variable (h : Places D.ν F P A B δ)

lemma aligned (ha : Readings D F n J δ A) (hb : Readings D F n K δ B)
    (hj : Confined J b R) (hk : Confined K b R) : h.Aligned b R := by
  intro i
  rw [h.width]
  rcases List.mem_append.mp (h.covers i) with hl|hr
  · exact ha.support hj hl
  exact hb.support hk hr

lemma nearby (i : Fin P.count) :
    |(translate P.s b i).v - ((h.original i).v-b)| ≤ δ := by
  rw [translate,show (P.s i).v + -b - ((h.original i).v-b) =
    (P.s i).v - (h.original i).v by ring]
  exact h.rapidity i

lemma small (ha : h.Aligned b R) (hr : 0 < R) (hm : δ*R ≤ 1/4) :
    ∀ i, Small R (translate P.s b i) :=
  fun i => small_of_mesh hr hm (ha i).2 (ha i).1 (h.nearby i)

theorem accuracy (ha : h.Aligned b R) (hr : 0 < R)
    (hs : ∀ i, Small R (translate P.s b i)) (θ : ℝ) (L : List (Fin P.count)) :
    |n*elapsed (params hs (-Arc.arc θ)) n L -
        reading n (L.map h.original) (fun v => clockDensity R θ (v-b))| ≤
      30*R^3*δ*RankOne.duration n id (L.map h.original) := by
  induction L with
  | nil => simp [elapsed,reading,RankOne.duration]
  | cons i L ih =>
    have hs' := argument_square hr (hs i) (ha i).2 (ha i).1 (h.nearby i) θ
    let z := params hs (-Arc.arc θ) i
    let v := (h.original i).v-b
    let r := (h.original i).r
    have he : |z.re^2-r^2*clockDensity R θ v| ≤ 30*R^3*δ*r^2 := by
      change |z.re^2-(P.s i).r^2*clockDensity R θ v| ≤ 30*R^3*δ*(P.s i).r^2 at hs'
      rw [h.width] at hs'
      exact hs'
    have ht : |n*clock n z.re - r^2/((n:ℝ)+1)*clockDensity R θ v| ≤
        30*R^3*δ*(r^2/((n:ℝ)+1)) := by
      have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
      have hu : (0:ℝ) < n+1 := by positivity
      rw [show n*clock n z.re - r^2/((n:ℝ)+1)*clockDensity R θ v =
        (z.re^2 - r^2*clockDensity R θ v)/(n+1) by unfold clock; field_simp,
        abs_div,abs_of_pos hu,← mul_div_assoc]
      exact div_le_div_of_nonneg_right he hu.le
    simp only [elapsed,reading,RankOne.duration,id_eq,List.map_cons,List.sum_cons,mul_add]
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add ht ih)

lemma front_clock (ha : h.Aligned b R) (hr : 0 < R) (hA : Readings D F n J δ A)
    (hs : ∀ i, Small R (translate P.s b i)) (θ : ℝ) :
    |n*elapsed (params hs (-Arc.arc θ)) n P.L - measured J b R θ| ≤ 30*R^3*δ*total J := by
  have he := h.accuracy ha hr hs θ P.L
  rw [h.left,hA.cost,hA.total_eq] at he
  exact he

lemma side_clock (ha : h.Aligned b R) (hr : 0 < R) (hB : Readings D F n K δ B)
    (hs : ∀ i, Small R (translate P.s b i)) (θ : ℝ) :
    |n*elapsed (params hs (-Arc.arc θ)) n P.M - measured K b R θ| ≤ 30*R^3*δ*total K := by
  have he := h.accuracy ha hr hs θ P.M
  rw [h.right,hB.cost,hB.total_eq] at he
  exact he

end Places

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
