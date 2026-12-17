import Kpz.ThermalPressure.Growth
import Kpz.ThermalPressure.HarmonicOrder

/-!
# Growth estimates under shifts and adjacent rectangles
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


def touching (i j : RowIndex d) := width i ≤ 2*width j ∧ width j ≤ 2*width i

lemma self_touching (i : RowIndex d) : touching i i := by
  constructor <;> linarith [width_pos i]

lemma hor_touching (i : RowIndex d) : ∀ j ∈ H i, touching i j := by
  rcases i with ⟨a,_|n⟩
  · intro j hj
    simp only [H,ite_true,Finset.mem_singleton] at hj
    subst j
    norm_num [touching,width]
  intro j hj
  simp [H] at hj
  rcases hj with rfl | rfl <;> unfold touching width <;> simp only [Nat.cast_add,Nat.cast_one]
    <;> constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) n]

lemma ver_touching (i : RowIndex d) : ∀ j ∈ V i, touching i j := by
  intro j hj
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hj
  exact self_touching i

lemma Remote.around {P : RowIndex d → ℂ → Prop}
    (h : Remote P) : Remote fun i z => ∀ j, touching i j → P j z :=
  h.nearby.mono fun _ z he j hj => he j hj.1 hj.2 z (by simp)

lemma cost_compare {p q : ℕ} {C : ℝ} (hC : 0 ≤ C) {j : RowIndex d} (hj : touching i j) :
    C * width j ^ p / scale j z ^ q ≤
      (C * 2^p * 2^q) * width i ^ p / scale i z ^ q := by
  have he : scale i z ≤ 2 * scale j z := by
    unfold scale;linarith [hj.1,abs_nonneg z.re]
  have hp := width_pos i
  have hq := width_pos j
  have hs := zero_lt_one.trans_le (scale_one i z)
  have ht := zero_lt_one.trans_le (scale_one j z)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ C*(2*width i)^p * (2*scale j z)^q := by gcongr;exact hj.2
    _ = _ := by rw [mul_pow,mul_pow];ring

variable {p q : ℕ} {F G : Family d}

lemma Growth.touch (h : Growth p q F) :
    ∃ C : ℝ, 0 ≤ C ∧ Remote fun i z => ∀ j, touching i j →
        ‖F j z‖ ≤ C * width i ^ p / scale i z ^ q := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C*2^p*2^q,by positivity,h.around.mono fun i z he j hj => ?_⟩
  exact (he j hj).trans (cost_compare hC hj)

lemma Growth.neighbours (h : Growth p q F)
    {B : RowIndex d → Finset (RowIndex d)}
    (hb : ∀ i, (B i).card ≤ 2) (ht : ∀ i, ∀ j ∈ B i, touching i j) :
    Growth p q (fun i z => ∑ j ∈ B i, F j z) := by
  obtain ⟨C,hC,h⟩ := h.touch
  refine ⟨2*C,by positivity,h.mono fun i z he => ?_⟩
  have hp := width_pos i
  have hs := zero_lt_one.trans_le (scale_one i z)
  refine ((norm_sum_le ..).trans (Finset.sum_le_sum fun j hj => he j (ht i j hj))).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (show ((B i).card:ℝ) ≤ 2 from by exact_mod_cast hb i)
    (by positivity)).trans_eq (by ring)

lemma Growth.hor (h : Growth p q F) : Growth p q (hor F) :=
  h.neighbours horizontal_card hor_touching

lemma Growth.ver (h : Growth p q F) : Growth p q (ver F) :=
  h.neighbours vertical_card ver_touching

lemma Growth.from_tail (h : ∀ a : Jet.Plane d, TailBound q (fun n => F (a,n))) :
    Growth 2 q F := by
  obtain ⟨C,L,hC,he⟩ := TailBound.uniform (f:=fun a n => F (a,n)) h
  exact ⟨C,hC,(Remote.cone_far d L).mono fun i z ht => (he i.1 i.2 z ht.1 ht.2).1⟩

lemma principal_growth (d : ℕ) :
    Growth 2 5 (harmonic (d:=d) - leading) :=
  Growth.from_tail principal_tail

lemma leading_growth (d : ℕ) : Growth 2 4 (leading (d:=d)) := by
  refine ⟨64*(1+d),by positivity,(Remote.cone_far d 0).mono fun i z he => ?_⟩
  have hs := zero_lt_one.trans_le (scale_one i z)
  have hf : scale i z ^ 2 / 8 ≤ ‖quadratic i z‖ := by linarith [cone_denom i he.1]
  rw [leading,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (variance_bound i).1]
  refine (div_le_div₀ (by positivity) (variance_bound i).2 (by positivity)
    (pow_le_pow_left₀ (by positivity) hf 2)).trans_eq ?_
  field_simp
  ring

end Kpz.ThermalPressure
