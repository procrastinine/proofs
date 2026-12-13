module

public import Quench.Kubo.WaveTail
public import Quench.Kubo.WaveCells

/-!
# Uniform tails for the rescaled response at every time
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Kubo

open Real
open scoped Classical

variable {n : ℕ} {p : ℝ} {k : ℤ}

open MeasureTheory

variable {Q ε : ℝ} {F : ℤ → ℝ}

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {f : C → ℝ}
  {β N δ B : ℝ}

def weightedMode (β t r : ℝ) (f : C → ℝ) (n : ℕ) (Q A : ℝ) (k : ℤ) :=
  cos (r*(k/Q)) * mode β t f n (waveNumber n k) / A

def slice (β t r : ℝ) (f : C → ℝ) (n : ℕ) (Q A : ℝ) :=
  cells n Q (weightedMode β t r f n Q A)

theorem slice_integrable (hQ : 0 < Q) (β t r : ℝ) (f : C → ℝ) (n : ℕ) (A : ℝ) :
    Integrable (slice β t r f n Q A) :=
  cells_integrable hQ _ _

variable [NeZero n]

theorem slice_inverse (hN : 0 < N) (β t A : ℝ) (f : C → ℝ) (d : Fin n) :
    (∫ κ, slice β t (2*π*d.val/N) f n (n/N) A κ) =
      N * deriv (localized β (β*t/(2*π)) f f n d.val) 0 / A := by
  have hn := NeZero.pos n
  have he (k : ℤ) : 2*π*d.val/N*(k/(n/N)) = waveNumber n k*d.val := by
    unfold waveNumber
    field_simp
  rw [slice,cells_integral (by positivity)]
  simp only [weightedMode,he,← sum_div,mode_inverse]
  field_simp

theorem wave_large {D : ℕ} (hN : 0 < N) (hd : 0 < δ) (hD : δ*N ≤ D)
    (hk : δ⁻¹ ≤ |(k:ℝ)/(n/N)|) : 2*π ≤ D*|waveNumber n k| := by
  have hn := NeZero.pos n
  have he : waveNumber n k = 2*π/N*(k/(n/N)) := by rw [waveNumber]; field_simp
  rw [he,abs_mul,abs_of_pos (by positivity : 0 < 2*π/N)]
  refine le_trans ?_ (mul_le_mul hD (mul_le_mul_of_nonneg_left hk (by positivity))
    (by positivity) (by positivity))
  exact le_of_eq (by field_simp)

theorem slice_tail (hβ : 0 < β) (hf : ∑ i, f i = 0) (hN : 0 < N) (hB : 0 < β*B)
    (hd : 0 < δ) (hQ : 1 ≤ (n:ℝ)/N) (hn' : δ*N < n)
    (hs : ∀ d : ℕ, (d:ℝ) ≤ δ*N →
      |(N * ((Spatial.timeMode (bulkEnergy C) β f 0 0 n).re -
        (Spatial.timeMode (bulkEnergy C) β f 0 d n).re)) / B| ≤ ε)
    (t r : ℝ) :
    (∫ κ in (Set.Icc (-(δ⁻¹+1)) (δ⁻¹+1))ᶜ, |slice β t r f n (n/N) (β*B) κ|) ≤ 2*ε := by
  have hn := NeZero.pos n
  have hb : 0 < B := pos_of_mul_pos_right hB hβ.le
  let D := ⌊δ*N⌋₊ + 1
  let F (j : Fin n) := mode β 0 f n (waveNumber n (signedIndex j)) / (β*B)
  let p (j : Fin n) := waveNumber n (signedIndex j)
  refine le_trans (cells_tail hQ _ _ _) ?_
  rw [inv_mul_le_iff₀ (show 0 < (n:ℝ)/N by positivity),mul_left_comm ((n:ℝ)/N) 2]
  apply tail_weight (D := D) (F := F) (p := p) (by unfold D; omega)
  · intro j
    exact div_nonneg ((abs_nonneg _).trans (mode_bound hβ.le hf _ 0)) hB.le
  · exact fun j => waveNumber_bound (signedIndex_included j)
  · intro j
    split
    · rename_i hj
      refine Or.inr ⟨?_,wave_large hN hd (Nat.lt_floor_add_one _ |>.le.trans_eq ?_) hj⟩
      · dsimp only [weightedMode,F]
        rw [abs_div,abs_of_pos hB,abs_mul]
        exact div_le_div_of_nonneg_right
          ((mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans
            (mode_bound hβ.le hf _ t)) hB.le
      · unfold D
        push_cast
        rfl
    · exact Or.inl rfl
  · intro d hd'
    have hd₁ : (d:ℝ) ≤ δ*N := by
      rw [mem_range] at hd'
      exact (Nat.cast_le.mpr (Nat.le_of_lt_succ hd')).trans (Nat.floor_le (by positivity))
    let j : Fin n := ⟨d,by exact_mod_cast hd₁.trans_lt hn'⟩
    dsimp only [F,p]
    simp only [div_mul_eq_mul_div,← sum_div]
    rw [mode_static hβ.le hf j,← div_mul_eq_mul_div (n:ℝ) N ε]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (hs d hd₁)) (by positivity : 0 ≤ (n:ℝ)/N))
    exact le_of_eq (by dsimp only [j];field_simp)

end Quench.Potts.Kubo
end
