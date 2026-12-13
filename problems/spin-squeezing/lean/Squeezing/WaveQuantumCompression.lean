module

public import Squeezing.WaveQuantumRows
public import Squeezing.WaveQuantumBox

@[expose] public section

/-!
# Compressing a two-site occupation matrix to one site
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {A B : Mode E} {X Y : Block E} {v : ℕ → ℕ → E}
variable {l k : ℕ} {R s c d : ℝ}

variable {r m : ℕ}

def trimBox (r : ℕ) (v : ℕ → ℕ → E) : ℕ → ℕ → E :=
  fun i => if i < r then trim r (v i) else 0

omit [NormedSpace ℂ E] in
theorem trimBox_low (v : ℕ → ℕ → E) {i j : ℕ} (hi : i < r) (hj : j < r) :
    trimBox r v i j = v i j := by rw [trimBox,ite_eq_left hi,trim,ite_eq_left hj]

omit [NormedSpace ℂ E] in
theorem trimBox_mass (v : ℕ → ℕ → E) (hr : r ≤ l) :
    box l (trimBox r v) = box r v := by
  rw [←sq_eq_sq₀ (box_nonneg _ _) (box_nonneg _ _),box_sq,box_sq]
  symm
  calc
    _ = ∑ i ∈ range r, ∑ j ∈ range l, ‖trimBox r v i j‖^2 := by
      apply sum_congr rfl
      intro i hi
      rw [trimBox,ite_eq_left (mem_range.mp hi)]
      calc
        _ = ∑ j ∈ range r, ‖trim r (v i) j‖^2 :=
          sum_congr rfl (fun j hj => by rw [trim,ite_eq_left (mem_range.mp hj)])
        _ = _ := sum_subset (range_mono hr) (fun j _ hj => by
          simp [trim,show ¬j < r by simpa using hj])
    _ = _ := sum_subset (range_mono hr) (fun i _ hi => by
      simp [trimBox,show ¬i < r by simpa using hi])

omit [NormedSpace ℂ E] in
theorem box_mono (v : ℕ → ℕ → E) (hr : r ≤ l) :
    box r v ≤ box l v := by
  rw [←sq_le_sq₀ (box_nonneg _ _) (box_nonneg _ _),box_rows,box_rows]
  apply (sum_le_sum (fun i _ => pow_le_pow_left₀ (mass_nonneg _ _) (mass_mono hr (v i)) 2)).trans
  exact sum_le_sum_of_subset_of_nonneg (range_mono hr) (fun _ _ _ => sq_nonneg _)

abbrev Slice (l : ℕ) (E : Type*) [NormedAddCommGroup E] := PiLp 2 (fun _ : Fin l => E)

def pack (l : ℕ) : (ℕ → ℕ → E) →ₗ[ℂ] (ℕ → Slice l E) where
  toFun v i := segment l (v i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def unpack (l : ℕ) : (ℕ → Slice l E) →ₗ[ℂ] (ℕ → ℕ → E) where
  toFun v i j := if h : j < l then v i ⟨j,h⟩ else 0
  map_add' u v := by
    funext i j
    simp only [Pi.add_apply]
    split <;> simp
  map_smul' z v := by
    funext i j
    simp only [RingHom.id_apply,Pi.smul_apply]
    split <;> simp

theorem unpack_pack (l : ℕ) (v : ℕ → ℕ → E) (i : ℕ) :
    unpack l (pack l v) i = trim l (v i) := by
  funext j
  by_cases hj : j < l <;> simp [trim,hj,unpack,pack,segment]

theorem pack_unpack (v : ℕ → Slice l E) : pack l (unpack l v) = v := by
  funext i
  apply PiLp.ext
  intro j
  simp [pack,unpack,segment]

theorem pack_mass (l : ℕ) (v : ℕ → ℕ → E) : mass l (pack l v) = box l v := by
  rw [←sq_eq_sq₀ (mass_nonneg _ _) (box_nonneg _ _),mass_sq,box_rows]
  rfl

theorem unpack_mass (v : ℕ → Slice l E) : box l (unpack l v) = mass l v := by
  rw [←pack_mass,pack_unpack]

theorem pack_trimBox (l r : ℕ) (v : ℕ → ℕ → E) :
    trim r (pack l (trimBox r v)) = pack l (trimBox r v) := by
  funext i
  rw [trim]
  split
  · rfl
  next hi => simp [pack,trimBox,hi,segment]; rfl

theorem unpack_trimBox (hr : r ≤ l) (v : ℕ → ℕ → E) :
    unpack l (pack l (trimBox r v)) = trimBox r v := by
  funext i j
  rw [unpack_pack,trim]
  split
  · rfl
  next hj =>
    have hj' : ¬j < r := by omega
    by_cases hi : i < r <;> simp [trimBox,hi,trim,hj']

def through (l : ℕ) (X : Block E) : Mode (Slice l E) :=
  (pack l).comp (X.comp (unpack l))

theorem pack_letter (b : Bool) (l : ℕ) (v : ℕ → ℕ → E) :
    pack l (left (letter b) v) = letter b (pack l v) := by cases b <;> rfl

theorem unpack_letter (b : Bool) (v : ℕ → Slice l E) :
    unpack l (letter b v) = left (letter b) (unpack l v) := by
  funext i j
  rw [left_apply]
  cases b <;> simp [letter,down_apply,up_apply,unpack,smul_dite]

theorem through_bracket (l : ℕ) (X : Block E) (b : Bool) (v : ℕ → Slice l E) :
    bracket (letter b) (through l X) v = pack l (bracket (left (letter b)) X (unpack l v)) := by
  change letter b (pack l (X (unpack l v))) - pack l (X (unpack l (letter b v))) =
    pack l (left (letter b) (X (unpack l v))-X (left (letter b) (unpack l v)))
  rw [map_sub,pack_letter,unpack_letter]

end Squeezing.WaveQuantum
