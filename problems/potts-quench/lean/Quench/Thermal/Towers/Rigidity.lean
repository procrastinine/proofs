module

public import Quench.Thermal.Towers.Weights

/-!
# Rigidity under the two matrix identities

For separated offsets and a subcritical count the higher family
vanishes. The lower coefficients are a product of explicit gamma
ratios, up to one nonnegative scalar. A telescoping formula for the
partial sums gives separate sharp bounds on each chiral index.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Real

namespace Quench.Tower

variable {ν μ : Matrix} {o : Offsets} {u v : ℝ}

def ProductLaw (o : Offsets) (ν μ : Matrix) :=
  (∀ i j, μ i j = 0) ∧ ∃ A : ℝ, 0 ≤ A ∧
    ∀ i j, ν i j = A * o.coeffs i * o.coeffs j

theorem weighted_rigidity (hν : Positive ν) (hμ : Positive μ)
    (hv : v < min (2*o.p) o.B) (hv₁ : FiniteTest ν (radial v))
    (hv₂ : FiniteTest μ (radial v)) (h : Compatible o (o.weight ν) (o.weight μ)) :
    ProductLaw o ν μ := by
  have he : 0 < min o.γ ((2*o.p-v)/2) :=
    lt_min o.γ_pos (by linarith [(lt_min_iff.mp hv).1])
  obtain ⟨e,he₀,he⟩ := exists_between he
  have he' : e ∈ Ioo 0 o.γ := ⟨he₀,(lt_min_iff.mp he).1⟩
  have het := (lt_min_iff.mp he).2
  have ha : -o.c < min 0 (o.p-v) :=
    lt_min (neg_lt_zero.mpr o.c_pos) (by linarith [(lt_min_iff.mp hv).2,o.B_eq])
  obtain ⟨a,ha₀,ha⟩ := exists_between ha
  have ha' := (lt_min_iff.mp ha).1.le
  have hav := (lt_min_iff.mp ha).2
  have has : o.Strip a := ⟨ha₀,ha'.trans_lt o.δ_mem.1⟩
  obtain ⟨b,hb₀,hb⟩ := exists_between ha₀
  have hbs : o.Strip b := ⟨hb₀,hb.trans has.2⟩
  have hw := o.weight_moment hν hv₁ has ha' (by linarith)
  have hm := o.weight_ordered hμ hv₂ (o.v_power has) (o.v_power (o.strip_pos he'))
    (by linarith) (by linarith)
  have hx := o.weight_ordered hμ hv₂ (o.v_power hbs) (power_J (2*e-b))
    (by linarith) (by linarith)
  obtain ⟨_,hz,hf⟩ := h.split hbs he' hb ha' hw hm hx
  exact ⟨Offsets.vanish hz,_,div_nonneg h.lower.mass_nonneg (sq_nonneg _),Offsets.unweight hf⟩

theorem matrix_rigidity (hν : Positive ν) (hμ : Positive μ)
    (hu : u < min (2*o.p) o.B) (h₁ : Growth ν u) (h₂ : Growth μ u)
    (h : Compatible o (o.weight ν) (o.weight μ)) : ProductLaw o ν μ := by
  obtain ⟨v,hv,hv'⟩ := exists_between
    (max_lt (lt_min (mul_pos (by norm_num : (0:ℝ) < 2) o.p_pos) o.B_mem.1) hu)
  exact weighted_rigidity hν hμ hv'
    (h₁.summable hν (max_lt_iff.mp hv).1 (max_lt_iff.mp hv).2)
    (h₂.summable hμ (max_lt_iff.mp hv).1 (max_lt_iff.mp hv).2) h

namespace Offsets

open Finset
variable (o : Offsets)

theorem coeffs_pos (i : ℕ) : 0 < o.coeffs i :=
  R_pos (by linarith [o.positive]) zero_lt_one i

theorem coeffs_partial (M : ℕ) :
    2*o.α * ∑ i ∈ range M, o.coeffs i = M * o.coeffs M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ,mul_add,ih,Nat.cast_succ]
    unfold coeffs
    rw [R_succ (by linarith [o.positive]) zero_lt_one]
    field_simp

theorem coeffs_sum_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ M : ℕ, ∑ i ∈ range M, o.coeffs i ≤ B * (M:ℝ)^(2*o.α) := by
  have hp : 0 < 2*o.α := by linarith [o.positive]
  have ht : 2*o.α-1 < 0 := by linarith [o.gap,o.upper]
  obtain ⟨C,hC,h⟩ := (R_power hp zero_lt_one).upper
  refine ⟨C/(2*o.α),div_pos hC hp,fun M => ?_⟩
  rcases eq_zero_or_pos M with rfl|hM
  · simp [zero_rpow hp.ne']
  have hm : (0:ℝ) < M := by exact_mod_cast hM
  apply le_of_mul_le_mul_left _ hp
  rw [o.coeffs_partial,← mul_assoc,mul_div_cancel₀ _ hp.ne']
  refine (mul_le_mul_of_nonneg_left (h M) hm.le).trans ?_
  have hh := rpow_le_rpow_of_nonpos hm (show (M:ℝ) ≤ J M by simp [J]) ht.le
  rw [rpow_sub_one hm.ne'] at hh
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh hC.le) hm.le)
  field_simp
  exact le_rfl

end Offsets

theorem ProductLaw.rectangle (h : ProductLaw o ν μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M N : ℕ,
      (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range N, ν i j) ≤
        C * ((M:ℝ)*N)^(2*o.α) := by
  obtain ⟨_,A,hA,h⟩ := h
  obtain ⟨B,hB,hb⟩ := o.coeffs_sum_bound
  refine ⟨A*(B*B),by positivity,fun M N => ?_⟩
  simp only [h,← Finset.mul_sum,← Finset.sum_mul]
  rw [mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),mul_assoc A,mul_assoc A (B*B),mul_mul_mul_comm B B]
  have hp (m : ℕ) : 0 ≤ ∑ i ∈ Finset.range m, o.coeffs i :=
    Finset.sum_nonneg fun _ _ => (o.coeffs_pos _).le
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hb M) (hb N) (hp N) ((hp M).trans (hb M))) hA

end Quench.Tower
end
