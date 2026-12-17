import Kpz.ThermalPressure.Sector

/-!
# Polynomial bounds in the rectangular width and the rapidity
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


def Growth (p q : ℕ) (F : Family d) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ Remote fun i z => ‖F i z‖ ≤ C * width i ^ p / scale i z ^ q

namespace Growth

variable {p q r s : ℕ} {F G : Family d}

lemma congr (h : Growth p q F) (he : Remote fun i z => F i z = G i z) :
    Growth p q G := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,(h.and he).mono fun _ _ ⟨hx,hy⟩ => hy ▸ hx⟩

lemma zero (p q : ℕ) : Growth p q (0 : Family d) :=
  ⟨0,le_rfl,Remote.all fun _ _ => by simp⟩

lemma add (h : Growth p q F) (g : Growth p q G) : Growth p q (F+G) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,g⟩ := g
  refine ⟨C+D,by positivity,(h.and g).mono fun i z he => ?_⟩
  rw [Pi.add_apply,Pi.add_apply,add_mul,add_div]
  exact (norm_add_le ..).trans (add_le_add he.1 he.2)

lemma neg (h : Growth p q F) : Growth p q (-F) := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,h.mono fun _ _ he => by simpa only [Pi.neg_apply,norm_neg] using he⟩

lemma sub (h : Growth p q F) (g : Growth p q G) : Growth p q (F-G) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

lemma smul (h : Growth p q F) (c : ℂ) : Growth p q (c • F) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨‖c‖*C,by positivity,h.mono fun i z ht => ?_⟩
  simp only [Pi.smul_apply,norm_smul,mul_assoc,mul_div_assoc]
  rw [←mul_div_assoc C]
  exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)

lemma mul (h : Growth p q F) (g : Growth r s G) : Growth (p+r) (q+s) (F*G) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,g⟩ := g
  refine ⟨C*D,by positivity,(h.and g).mono fun i z he => ?_⟩
  rw [Pi.mul_apply,Pi.mul_apply,norm_mul,pow_add,pow_add]
  have hs := zero_lt_one.trans_le (scale_one i z)
  have hw := width_pos i
  exact (mul_le_mul he.1 he.2 (norm_nonneg _) (by positivity)).trans_eq (by ring)

lemma power (h : Growth p q F) (j : ℕ) : Growth (p*j) (q*j) (F^j) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C^j,by positivity,h.mono fun i z he => ?_⟩
  rw [Pi.pow_apply,Pi.pow_apply,norm_pow,pow_mul,pow_mul]
  exact (pow_le_pow_left₀ (norm_nonneg _) he j).trans_eq (by rw [div_pow,mul_pow])

lemma sum {ι : Type} (s : Finset ι) (f : ι → Family d)
    (h : ∀ a ∈ s, Growth p q (f a)) :
    Growth p q (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty];exact zero _ _
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

lemma relax (h : Growth p q F) (hs : s ≤ q) (hr : p+s ≤ r+q) :
    Growth r s F := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,h.mono fun i z he => he.trans ?_⟩
  have h₁ := width_one i
  have h₂ := scale_one i z
  rw [div_le_div_iff₀ (pow_pos (by linarith) _) (pow_pos (by linarith) _),
    mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  calc
    _ ≤ width i ^ (r+(q-s)) * scale i z ^ s :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h₁ (by omega)) (by positivity)
    _ = width i ^ r * (width i ^ (q-s) * scale i z ^ s) := by rw [pow_add,mul_assoc]
    _ ≤ width i ^ r * (scale i z ^ (q-s) * scale i z ^ s) := by gcongr;exact width_scale i z
    _ = _ := by rw [←pow_add,Nat.sub_add_cancel hs]

lemma small (h : Growth p q F) (hq : p < q) {ε : ℝ} (hε : 0 < ε) :
    Remote fun i z => ‖F i z‖ ≤ ε := by
  obtain ⟨C,hC,h⟩ := h.relax (s:=1) (r:=0) (by omega) (by omega)
  refine (h.and (Remote.far d (C/ε))).mono fun i z he => he.1.trans ?_
  rw [pow_zero,mul_one,pow_one,div_le_iff₀ (zero_lt_one.trans_le (scale_one i z)),mul_comm ε]
  exact (div_le_iff₀ hε).mp he.2

end Growth

end Kpz.ThermalPressure
