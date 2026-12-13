module

public import Squeezing.WaveQuantumMass

@[expose] public section

/-!
# Propagation of occupation support under commutators
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {A B : Mode E} {ψ : ℕ → E} {r n m l q : ℕ} {R D c d : ℝ}

/-- Only the first r rows and columns can be nonzero. -/
structure Supported (r : ℕ) (A : Mode E) : Prop where
  out : ∀ v i, r ≤ i → A v i = 0
  input : ∀ v w : ℕ → E, (∀ i < r, v i = w i) → A v = A w

theorem Supported.grow (h : Supported r A) (hr : r ≤ l) : Supported l A :=
  ⟨fun v i hi => h.out v i (hr.trans hi),
   fun v w he => h.input v w fun i hi => he i (hi.trans_le hr)⟩

theorem Supported.add (h : Supported r A) (g : Supported r B) : Supported r (A+B) where
  out v i hi := by simp [h.out v i hi,g.out v i hi]
  input v w he := by rw [LinearMap.add_apply,h.input v w he,g.input v w he,LinearMap.add_apply]

theorem Supported.scale (h : Supported r A) (z : ℂ) : Supported r (z • A) where
  out v i hi := by simp [h.out v i hi]
  input v w he := by rw [LinearMap.smul_apply,h.input v w he,LinearMap.smul_apply]

theorem Supported.product (h : Supported r A) (g : Supported r B) : Supported r (A*B) where
  out v i hi := h.out (B v) i hi
  input v w he := by rw [mul_apply_eq_comp,g.input v w he,mul_apply_eq_comp]

theorem Supported.step (h : Supported r A) (b : Bool) :
    Supported (r+1) (bracket (letter b) A) := by
  constructor
  · intro v i hi
    change letter b (A v) i - A (letter b v) i = 0
    rw [h.out _ i (by omega),sub_zero]
    cases b
    · rw [letter,down_apply,h.out _ _ (by omega),smul_zero]
    rw [letter,up_apply,h.out _ _ (by omega),smul_zero]
  intro v w hv
  have hh : A (letter b v) = A (letter b w) := by
    apply h.input
    intro i hi
    cases b
    · rw [letter,down_apply,down_apply,hv (i+1) (by omega)]
    rw [letter,up_apply,up_apply,hv (i-1) (by omega)]
  change letter b (A v) - A (letter b v) = letter b (A w) - A (letter b w)
  rw [hh,h.input v w (fun i hi => hv i (by omega))]

theorem Supported.iterate (h : Supported r A) (bs : List Bool) :
    Supported (r+bs.length) (nested (bs.map letter) A) := by
  induction bs generalizing r A with
  | nil => exact h
  | cons b bs ih =>
    simp only [List.map_cons,List.length_cons,nested]
    simpa only [add_assoc,add_comm 1] using ih (h.step b)

/-- The cutoff commutes with the output restriction and kills high
input occupations. The middle factor may be unbounded. -/
theorem sandwich (A : Mode E) {f : Weight} (hf : ∀ i : ℕ, r ≤ i → f i = 0) :
    Supported r (diag f*A*diag f) := by
  constructor
  · intro v i hi
    rw [mul_apply_eq_comp,mul_apply_eq_comp,diag_apply,hf _ hi,Complex.ofReal_zero,zero_smul]
  intro v w he
  have hh : diag f v = diag f w := by
    funext i
    rw [diag_apply,diag_apply]
    rcases lt_or_ge i r with hi|hi
    · rw [he _ hi]
    rw [hf _ hi,Complex.ofReal_zero,zero_smul,zero_smul]
  simp only [mul_apply_eq_comp,hh]

theorem cutoff_support (A : Mode E) (R : ℝ) (k : ℕ) (hr : R+R/4 < (r:ℝ)) :
    Supported r (diag (cutoff R k)*A*diag (cutoff R k)) := by
  apply sandwich
  intro i hi
  apply cutoff_zero
  push_cast
  exact hr.trans_le (by exact_mod_cast hi)

omit [NormedSpace ℂ E] in
theorem mass_restrict {v : ℕ → E} (h : ∀ i, r ≤ i → v i = 0) (l : ℕ) :
    mass l v ≤ mass r v := by
  rcases le_total l r with hl|hl
  · exact mass_mono hl _
  apply le_of_eq
  rw [←sq_eq_sq₀ (mass_nonneg _ _) (mass_nonneg _ _),mass_sq,mass_sq]
  symm
  apply sum_subset (range_mono hl)
  intro i _ hi
  simp [h i (le_of_not_gt (by simpa using hi))]

theorem Supported.estimate (h : Supported r A) (g : Form R D q n c A)
    (hR : 0 < R) (hr : (r:ℝ)+n ≤ 4*R) (v : ℕ → E) (l : ℕ) :
    mass l (A v) ≤ c*mass r v := by
  let w := fun i => if i < r then v i else 0
  have he : ∀ i < r, w i = v i := fun i hi => ite_eq_left hi
  have hz : ∀ i, r ≤ i → w i = 0 := fun i hi => ite_eq_right (not_lt.mpr hi)
  have hw : mass r w = mass r v := by
    rw [←sq_eq_sq₀ (mass_nonneg _ _) (mass_nonneg _ _),mass_sq,mass_sq]
    exact sum_congr rfl (fun i hi => by rw [he i (mem_range.mp hi)])
  rw [←h.input w v he,←hw]
  exact (mass_restrict (h.out w) l).trans ((g.estimate hR hr w).trans
    (mul_le_mul_of_nonneg_left (mass_restrict hz _) g.positive))

end Squeezing.WaveQuantum
