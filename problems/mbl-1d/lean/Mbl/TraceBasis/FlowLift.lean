module

public import Mbl.TraceBasis.Flow
public import Mbl.TraceBasis.Refinement

/-!
# Lifting an earlier coordinate test

Append a finite index to the coordinates. The old labels ignore this
index, so the transition mass of an old basis can only increase.
All transitions between different values of the new index have total
mass exactly equal to the drop in trace defect.
-/

@[expose] public section

noncomputable section

namespace Mbl.TraceBasis

open Finset Matrix Mbl.Memory MeasureTheory
open scoped ComplexOrder MatrixOrder

variable {K L B I J H : Type*} [Fintype K] [Fintype L] [Fintype B]
    [DecidableEq B] [DecidableEq H]

/-- Read an old coordinate label after a block enlargement. -/
def oldLabel (e : L ≃ K × B) (q : K → H) (j : L) := q (e j).1

omit [Fintype K] [Fintype B] [Fintype L] [DecidableEq B] in
lemma slice_off (e : L ≃ K × B) (q : K → H) (M : Matrix L L ℂ) (b : B) :
    slice e (off (oldLabel e q) M) b = off q (slice e M b) := by
  ext i j
  simp [slice, off, oldLabel, Matrix.blockDiag_apply]

variable [DecidableEq K] [DecidableEq L] [Nonempty K] [Nonempty B] [Nonempty L]
    {e : L ≃ K × B} {A : I → Matrix L L ℂ} {D : B → J → Matrix K K ℂ}
    {W : B → Matrix K K ℂ}

omit [Nonempty B] in
theorem Compresses.flow_mono (h : Compresses e A D)
    (ha : Measurement A) (hd : ∀ b, Measurement (D b))
    (hw : ∀ b, W b ∈ unitary (Matrix K K ℂ)) (q : K → H) :
    (∑ b, flow (D b) (W b) q) / (Fintype.card B : ℝ) ≤
      flow A (enlarge e W) (oldLabel e q) := by
  have hs (b : B) : HasSum (fun i => hsSq (slice e
      (off (oldLabel e q) (coords (enlarge e W) (A i))) b)) (flow (D b) (W b) q) := by
    obtain ⟨σ, hσ⟩ := h b
    simp_rw [slice_off, slice_coords, hσ]
    exact σ.hasSum_iff.mpr ((hd b).flow_sum (hw b) q)
  exact hasSum_le (fun _ => hsSq_slice e _)
    ((hasSum_sum (s := univ) (fun b _ => hs b)).div_const (Fintype.card B : ℝ))
    (ha.flow_sum (enlarge_unitary e hw) _)

/-- A joint observation of the previous label and the new subblock. -/
def jointLabel (e : L ≃ K × B) (q : K → H) (j : L) := (oldLabel e q j, (e j).2)

omit [Fintype K] [Fintype L] [Fintype B] [Nonempty K] [Nonempty B] [Nonempty L]
    [DecidableEq K] [DecidableEq L] in
lemma enlarge_slice_entry (e : L ≃ K × B) (q : K → H) (M : Matrix L L ℂ) (j k : L) :
    Complex.normSq (off (jointLabel e q) M j k) +
      Complex.normSq (enlarge e (slice e M) j k) =
    Complex.normSq (M j k) +
      Complex.normSq (enlarge e (fun b => off q (slice e M b)) j k) := by
  obtain ⟨⟨a,b⟩, rfl⟩ := e.symm.surjective j
  obtain ⟨⟨c,d⟩, rfl⟩ := e.symm.surjective k
  by_cases h : b = d
  · subst d
    simp [enlarge, slice, off, jointLabel, oldLabel, blockDiagonal_apply, blockDiag_apply,
      add_comm]
  · simp [enlarge, slice, off, jointLabel, oldLabel, blockDiagonal_apply, h]

omit [Nonempty K] [Nonempty B] [Nonempty L] [DecidableEq K] [DecidableEq L] in
lemma hsSq_joint (e : L ≃ K × B) (q : K → H) (M : Matrix L L ℂ) :
    hsSq (off (jointLabel e q) M) + (∑ b, hsSq (slice e M b)) / (Fintype.card B : ℝ) =
    hsSq M + (∑ b, hsSq (off q (slice e M b))) / (Fintype.card B : ℝ) := by
  rw [← hsSq_enlarge e (slice e M), ← hsSq_enlarge e (fun b => off q (slice e M b))]
  simp only [hsSq_eq_sum, ← add_div, ← sum_add_distrib]
  exact congrArg (· / (Fintype.card L : ℝ))
    (sum_congr rfl fun j _ => sum_congr rfl fun k _ => enlarge_slice_entry e q M j k)

/-- The new contribution to transition probability is exactly
the drop in trace defect. -/
theorem Compresses.flow_joint (h : Compresses e A D)
    (ha : Measurement A) (hd : ∀ b, Measurement (D b))
    (hw : ∀ b, W b ∈ unitary (Matrix K K ℂ)) (q : K → H) :
    flow A (enlarge e W) (jointLabel e q) + loss A A =
      (∑ b, (flow (D b) (W b) q + loss (D b) (D b))) / (Fintype.card B : ℝ) := by
  have hu := enlarge_unitary e hw
  let X (i : I) := coords (enlarge e W) (A i)
  have hs (b : B) : HasSum (fun i => hsSq (slice e (X i) b))
      (1 - loss (D b) (D b)) := by
    obtain ⟨σ, hσ⟩ := h b
    simp only [X, slice_coords, hσ, coords_hsSq (hw b)]
    exact σ.hasSum_iff.mpr (hd b).mass
  have ht (b : B) : HasSum (fun i => hsSq (off q (slice e (X i) b)))
      (flow (D b) (W b) q) := by
    obtain ⟨σ, hσ⟩ := h b
    simp only [X, slice_coords, hσ]
    exact σ.hasSum_iff.mpr ((hd b).flow_sum (hw b) q)
  have hm : HasSum (fun i => hsSq (X i)) (1 - loss A A) := by
    simpa only [X, coords_hsSq hu] using ha.mass
  have hl := (ha.flow_sum hu (jointLabel e q)).add
    ((hasSum_sum (s := univ) fun b _ => hs b).div_const (Fintype.card B : ℝ))
  have hr := hm.add ((hasSum_sum (s := univ) fun b _ => ht b).div_const (Fintype.card B : ℝ))
  have he := hl.unique (hr.congr_fun (fun i => hsSq_joint e q (X i)))
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, sub_div,
    div_self (by positivity)] at he
  rw [sum_add_distrib, add_div]
  linarith only [he]

end Mbl.TraceBasis
