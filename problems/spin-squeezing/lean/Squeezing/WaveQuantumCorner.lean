module

public import Squeezing.WaveQuantumCompression

@[expose] public section

/-!
# Two applications of the one-site variation estimate
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {A B : Mode E} {X Y : Block E} {v : ℕ → ℕ → E}
variable {l k : ℕ} {R s c d : ℝ}

variable {r : ℕ}

/-- The two bounds refer to the two endpoints separately. -/
structure GridVariation (l : ℕ) (c d : ℝ) (X : Block E) : Prop where
  first : 0 ≤ c
  second : 0 ≤ d
  left_bound : ∀ (b : Bool) v,
    box l (bracket (left (letter b)) X (trimBox l v)) ≤ c*box l v
  right_bound : ∀ (b : Bool) v,
    box l (bracket (right (letter b)) X (trimBox l v)) ≤ d*box l v

theorem unpack_trim (v : ℕ → Slice l E) :
    trimBox l (unpack l v) = unpack l (trim l v) := by
  funext i j
  by_cases hi : i < l <;> by_cases hj : j < l <;>
    simp [unpack,trimBox,trim,hi,hj]

theorem GridVariation.compressed (h : GridVariation l c d X) :
    Variation l c (through l X) := by
  refine ⟨h.first,?_⟩
  intro b k hk w
  have hh := h.left_bound b (unpack l (source k w))
  rw [unpack_trim,trim_source _ _ _ hk,unpack_mass] at hh
  rw [through_bracket,pack_mass]
  exact hh.trans (mul_le_mul_of_nonneg_left (mass_source _ _ _) h.first)

def embed : (ℕ → E) →ₗ[ℂ] (ℕ → ℕ → E) where
  toFun v i := if i = 0 then v else 0
  map_add' v w := by funext i; by_cases hi : i = 0 <;> simp [hi]
  map_smul' z v := by funext i; by_cases hi : i = 0 <;> simp [hi]

def corner (X : Block E) : Mode E :=
  (LinearMap.proj 0).comp (X.comp embed)

theorem embed_trim (v : ℕ → E) (hl : 0 < l) :
    trimBox l (embed v) = embed (trim l v) := by
  funext i j
  by_cases hi : i = 0 <;> by_cases hi' : i < l <;> by_cases hj : j < l <;>
    simp [embed,trimBox,trim,hi,hi',hj,hl]

theorem embed_mass (l : ℕ) (v : ℕ → E) (hl : 0 < l) : box l (embed v) = mass l v := by
  rw [←sq_eq_sq₀ (box_nonneg _ _) (mass_nonneg _ _),box_rows,
    sum_eq_single_of_mem 0 (mem_range.mpr hl)]
  · rfl
  intro i _ hi
  simp [embed,hi,mass_zero]

omit [NormedSpace ℂ E] in
theorem mass_first (v : ℕ → ℕ → E) (hl : 0 < l) : mass l (v 0) ≤ box l v := by
  rw [←sq_le_sq₀ (mass_nonneg _ _) (box_nonneg _ _),box_rows]
  exact single_le_sum (f:=fun i => mass l (v i)^2) (fun _ _ => sq_nonneg _)
    (mem_range.mpr hl)

theorem right_embed (A : Mode E) (v : ℕ → E) : right A (embed v) = embed (A v) := by
  funext i
  by_cases hi : i = 0 <;> simp [right_apply,embed,hi]

theorem corner_bracket (A : Mode E) (X : Block E) (v : ℕ → E) :
    bracket A (corner X) v = bracket (right A) X (embed v) 0 := by
  change A (X (embed v) 0) - X (embed (A v)) 0 = A (X (embed v) 0)-X (right A (embed v)) 0
  rw [right_embed]

theorem GridVariation.corner_bound (h : GridVariation l c d X) :
    Variation l d (corner X) := by
  refine ⟨h.second,?_⟩
  intro b k hk w
  have hl : 0 < l := by omega
  have hh := h.right_bound b (embed (source k w))
  rw [embed_trim _ hl,trim_source _ _ _ hk,embed_mass _ _ hl] at hh
  rw [corner_bracket]
  exact (mass_first _ hl).trans (hh.trans (mul_le_mul_of_nonneg_left (mass_source _ _ _) h.second))

theorem unpack_initial (v : ℕ → E) (l : ℕ) :
    unpack l (source 0 (segment l v)) = embed (trim l v) := by
  funext i j
  by_cases hi : i = 0 <;> by_cases hj : j < l <;>
    simp [unpack,embed,trim,source,hi,hj,segment]

omit [NormedSpace ℂ E] in
theorem trimBox_row (v : ℕ → ℕ → E) (hr : r ≤ l) (i : ℕ) :
    trim l (trimBox r v i) = trimBox r v i := by
  funext j
  rw [trim]
  split
  · rfl
  next hj =>
    have hh : ¬j < r := by omega
    by_cases hi : i < r <;> simp [trimBox,trim,hi,hh]

theorem center_through (X : Block E) (v : ℕ → ℕ → E) (hr : r ≤ l) :
    center (through l X) (pack l (trimBox r v)) =
      pack l ((X - right (corner X)) (trimBox r v)) := by
  funext i
  change segment l (X (unpack l (pack l (trimBox r v))) i) -
    segment l (X (unpack l (source 0 (segment l (trimBox r v i)))) 0) =
    segment l (X (trimBox r v) i)-segment l (X (embed (trimBox r v i)) 0)
  rw [unpack_trimBox hr,unpack_initial,trimBox_row _ hr]

end Squeezing.WaveQuantum
