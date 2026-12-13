module

public import Monitored.Reciprocal

/-!
# From conflicts to the coverage of specified sites
-/

@[expose] public section
noncomputable section

open Finset Monitored.Bonds

namespace Monitored.Exclusion

variable {E I : Type*} [Fintype E] (A : E → Finset I)

def touch (e f : E) := ∃ i ∈ A e, i ∈ A f

def incidence (z : E → ℝ) (i : I) := ∑ f, flag (i ∈ A f) * z f

def covered (x : Sample E) (i : I) := ∃ f, i ∈ A f ∧ Retain (touch A) x f

omit [Fintype E] in
theorem disjoint (x : Sample E) {i : I} {e f : E}
    (he : i ∈ A e) (hf : i ∈ A f) (ha : Retain (touch A) x e) (hb : Retain (touch A) x f) :
    e = f := by
  by_contra h
  have hu := ha.2 f (Ne.symm h) ⟨i,he,hf⟩
  rw [hb.1] at hu
  contradiction

theorem incidence_eq (x : Sample E) (i : I) :
    incidence A (active (touch A) x) i = flag (covered A x i) := by
  unfold incidence
  by_cases h : covered A x i
  · rw [flag_true h]
    obtain ⟨e,he,ha⟩ := h
    rw [sum_eq_single e]
    · simp [active,flag_true he,flag_true ha]
    · intro f _ hf
      rw [active,← flag_and]
      exact flag_false fun ⟨hi,hb⟩ => hf (disjoint A x hi he hb ha)
    · simp
  rw [flag_false h]
  apply sum_eq_zero
  intro f _
  rw [active,← flag_and]
  exact flag_false fun ⟨hi,hb⟩ => h ⟨f,hi,hb⟩

theorem neighbor_load {z : E → ℝ} (hz : ∀ f, 0 ≤ z f) (e : E) :
    ∑ f, flag (touch A e f) * z f ≤ ∑ i ∈ A e, incidence A z i := by
  unfold incidence
  rw [sum_comm (s := A e)]
  refine sum_le_sum fun f _ => ?_
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (hz f)
  by_cases h : touch A e f
  · rw [flag_true h]
    obtain ⟨i,hi,hf⟩ := h
    exact (flag_true hf).symm.trans_le (single_le_sum (f := fun i => flag (i ∈ A f))
      (fun _ _ => flag_nonneg _) hi)
  rw [flag_false h]
  exact sum_nonneg fun _ _ => flag_nonneg _

theorem pairs (hA : ∀ e, (A e).card = 2) : Conflicts (touch A) := by
  refine ⟨fun e => ?_,fun _ _ ⟨i,h,g⟩ => ⟨i,g,h⟩,fun x e => ?_⟩
  · obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (A e).card by rw [hA]; decide)
    exact ⟨i,hi,hi⟩
  apply (neighbor_load A (z := active (touch A) x) (fun _ => flag_nonneg _) e).trans
  calc
    _ ≤ ∑ _i ∈ A e, (1 : ℝ) := sum_le_sum fun i _ => (incidence_eq A x i).trans_le (flag_le _)
    _ = 2 := by simp [hA]

theorem loadAt_le (hA : ∀ e, (A e).card = 2) (P : Bonds E)
    (hl : ∀ i, incidence A P.p i ≤ 1/4) (e : E) : loadAt P (touch A) e ≤ 1/2 := by
  apply (neighbor_load A P.nonneg e).trans
  calc
    _ ≤ ∑ _i ∈ A e, (1/4 : ℝ) := sum_le_sum fun _ _ => hl _
    _ = 1/2 := by norm_num [hA]

def half (T : Finset I) (e : E) := (∑ i ∈ T, flag (i ∈ A e)) / 2

omit [Fintype E] in
theorem half_nonneg (T : Finset I) (e : E) : 0 ≤ half A T e :=
  div_nonneg (sum_nonneg fun _ _ => flag_nonneg _) (by norm_num)

omit [Fintype E] in
theorem half_le (hA : ∀ e, (A e).card = 2) (T : Finset I) (e : E) : half A T e ≤ 1 := by
  classical
  have he : (∑ i ∈ T, flag (i ∈ A e)) = ((T ∩ A e).card : ℝ) := by
    rw [show T ∩ A e = T.filter (fun i => i ∈ A e) by ext; simp,← sum_boole]
    exact sum_congr rfl fun i _ => by by_cases hi : i ∈ A e <;> simp [hi]
  rw [half,he,div_le_iff₀ (by norm_num : (0:ℝ) < 2),one_mul]
  exact_mod_cast (card_le_card inter_subset_right).trans_eq (hA e)

theorem halves (T : Finset I) (z : E → ℝ) :
    (∑ e, half A T e * z e) = (∑ i ∈ T, incidence A z i) / 2 := by
  simp only [half,div_eq_mul_inv,sum_mul,incidence, mul_right_comm _ (2:ℝ)⁻¹]
  simp only [← sum_mul]
  rw [sum_comm]
  simp only [sum_mul]

def total (T : Finset I) (x : Sample E) := ∑ i ∈ T, flag (covered A x i)

theorem hits_eq (T : Finset I) (x : Sample E) :
    hits (touch A) (half A T) x = total A T x / 2 := by
  simp only [hits,halves,incidence_eq,total]

variable [DecidableEq E]

theorem coverage (hA : ∀ e, (A e).card = 2) (P : Bonds E) (T : Finset I)
    (hu : ∀ i, incidence A P.p i ≤ 1/4) {a : ℝ} (ha : 0 ≤ a)
    (hl : ∀ i ∈ T, a ≤ incidence A P.p i) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    P.avg (fun x => 1 / (1 + t * total A T x)) ≤ 6 / (1 + t * (T.card * a / 2)) := by
  have h := reciprocal (pairs A hA) (loadAt_le A hA P hu)
    (half_nonneg A T) (half_le A hA T) ht ht'
  rw [halves] at h
  refine le_trans ?_ (h.trans ?_)
  · apply P.avg_mono
    intro x
    have hn : 0 ≤ total A T x := sum_nonneg fun _ _ => flag_nonneg _
    rw [invHits,hits_eq]
    gcongr
    linarith
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  gcongr
  simpa using sum_le_sum hl

end Monitored.Exclusion
