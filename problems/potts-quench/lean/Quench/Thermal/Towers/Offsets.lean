module

public import Quench.Thermal.Towers.Beta

/-!
# Two separated families of thermal levels

The lower and upper chiral offsets are α and β. After weighting both
indices by the same ratio of gamma functions, the Fourier identities
involve two positive matrices and one signed matrix. An initial state
labels a column. Thus the action on observables sums over the first
index.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Real

namespace Quench.Tower

abbrev Matrix := ℕ → ℕ → ℝ

def act (D : Matrix) (f : ℕ → ℝ) (i : ℕ) := ∑' j, D j i * f j

structure Offsets where
  α : ℝ
  β : ℝ
  positive : 0 < α
  gap : α+1/2 < β
  upper : β < 1-α

theorem sine_pos {a : ℝ} (ha : a ∈ Ioo 0 1) : 0 < sin (π*a) :=
  sin_pos_of_pos_of_lt_pi (mul_pos pi_pos ha.1) (mul_lt_of_lt_one_right pi_pos ha.2)

theorem nonPole_neg {a : ℝ} (ha : a ∈ Ioo 0 1) (i : ℕ) : NonPole (-(i:ℝ)-a) := by
  intro j h
  by_cases hij : j ≤ i
  · have he : (j:ℝ) ≤ i := by exact_mod_cast hij
    linarith [ha.1]
  have he : (i:ℝ) + 1 ≤ j := by exact_mod_cast Nat.lt_of_not_ge hij
  linarith [ha.2]

namespace Offsets

variable (o : Offsets) {r s t : ℝ}

def B := o.α + o.β
def p := 2*o.β - 1
def δ := o.β - o.α
def c := 1-o.δ
def γ := 1-2*o.c
def k := sin (π*o.c) / π

theorem β_pos : 0 < o.β := by linarith [o.positive,o.gap]
theorem B_mem : o.B ∈ Ioo 0 1 :=
  ⟨add_pos o.positive o.β_pos,by unfold B;linarith [o.upper]⟩
theorem δ_mem : o.δ ∈ Ioo 0 1 := by
  unfold δ
  constructor <;> linarith [o.positive,o.gap,o.upper]

theorem c_pos : 0 < o.c := sub_pos.mpr o.δ_mem.2
theorem c_lt : o.c < 1/2 := by unfold c δ;linarith [o.gap]
theorem c_mem : o.c ∈ Ioo 0 1 := ⟨o.c_pos,by linarith [o.c_lt]⟩
theorem γ_pos : 0 < o.γ := by unfold γ;linarith [o.c_lt]
theorem γ_lt : o.γ < o.δ := by unfold γ c;linarith [o.δ_mem.2]
theorem γ_lt_p : o.γ < o.p := by unfold γ p c δ;linarith [o.positive]
theorem p_lt : o.p < o.δ := by unfold p δ;linarith [o.upper]
theorem p_pos : 0 < o.p := o.γ_pos.trans o.γ_lt_p
theorem B_eq : o.B = o.p + o.c := by unfold B p c δ;ring
theorem k_pos : 0 < o.k := div_pos (sine_pos o.c_mem) pi_pos

def Strip (r : ℝ) := r ∈ Ioo (-o.c) o.δ

theorem strip_iff : o.Strip r ↔ o.c+r ∈ Ioo 0 1 := by
  simp only [Strip,mem_Ioo,c]
  constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith

theorem strip_zero : o.Strip 0 := ⟨neg_lt_zero.mpr o.c_pos,o.δ_mem.1⟩

theorem strip_pos (hr : r ∈ Ioo 0 o.γ) : o.Strip r :=
  ⟨(neg_lt_zero.mpr o.c_pos).trans hr.1,hr.2.trans o.γ_lt⟩

def ell := R o.c o.B
def v (r : ℝ) := R (o.c+r) o.c
def Λ (r : ℝ) := sin (π*o.c) / sin (π*(o.c+r))

theorem ell_power : Power o.ell (-o.p) := by
  rw [show -o.p = o.c-o.B by linarith [o.B_eq]]
  exact R_power o.c_pos o.B_mem.1

theorem v_power (hr : o.Strip r) : Power (o.v r) r := by
  have h := R_power ((o.strip_iff.mp hr).1) o.c_pos
  rw [add_sub_cancel_left] at h
  exact h

theorem v_zero (i : ℕ) : o.v 0 i = 1 := by
  rw [v,R,add_zero,div_self (G_pos o.c_pos i).ne']

theorem v_mono (hr : 0 ≤ r) : Monotone (o.v r) :=
  R_increasing o.c_pos (le_add_of_nonneg_right hr)

theorem v_cross (hr : o.Strip r) (hrs : r ≤ s) {i j : ℕ} (hij : j ≤ i) :
    o.v r i * o.v s j ≤ o.v s i * o.v r j := by
  have h := R_increasing (o.strip_iff.mp hr).1 (add_le_add_right hrs o.c) hij
  have gi := G_pos (o.strip_iff.mp hr).1 i
  have gj := G_pos (o.strip_iff.mp hr).1 j
  have ci := G_pos o.c_pos i
  have cj := G_pos o.c_pos j
  unfold v R at *
  rw [div_le_div_iff₀ gj gi] at h
  field_simp
  linarith

theorem Λ_pos (hr : o.Strip r) : 0 < o.Λ r :=
  div_pos (sine_pos o.c_mem) (sine_pos (o.strip_iff.mp hr))

theorem Λ_zero : o.Λ 0 = 1 := by
  rw [Λ,add_zero,div_self (sine_pos o.c_mem).ne']

theorem Λ_reflect (r : ℝ) : o.Λ (o.γ-r) = o.Λ r := by
  unfold Λ γ
  rw [show π*(o.c+(1-2*o.c-r)) = π-π*(o.c+r) by ring,sin_pi_sub]

theorem Λ_lower (hr : o.Strip r) (hn : r ≤ 0) : 1 ≤ o.Λ r := by
  have hp := (o.strip_iff.mp hr).1
  apply (one_le_div (sine_pos (o.strip_iff.mp hr))).mpr
  exact sin_le_sin_of_le_of_le_pi_div_two
    (by nlinarith [pi_pos]) (by nlinarith [o.c_lt,pi_pos]) (by nlinarith [pi_pos])

theorem Λ_lt (hr : r ∈ Ioo 0 o.γ) : o.Λ r < 1 := by
  have hh {t : ℝ} (ht : 0 < t) (hu : o.c+t ≤ 1/2) : o.Λ t < 1 := by
    refine (div_lt_one (sine_pos ⟨add_pos o.c_pos ht,by linarith⟩)).mpr ?_
    exact sin_lt_sin_of_lt_of_le_pi_div_two (by nlinarith [pi_pos,o.c_pos])
      (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
  by_cases h : o.c+r ≤ 1/2
  · exact hh hr.1 h
  rw [← o.Λ_reflect r]
  exact hh (sub_pos.mpr hr.2) (by unfold γ;linarith)

/-- A shift of the chiral frequency selects the denominator of the
Cauchy matrix. For a tower with offset λ the shift is 2λ. -/
def amp (t : ℝ) (i : ℕ) := o.k * R (1+t-o.B) t i * R o.B o.c i
def D (t : ℝ) (j i : ℕ) := o.amp t i * betaTerm o.c (i+t) j
def P := o.D (2*o.α)
def Q := o.D (2*o.β)
def E (j i : ℕ) := -o.amp (2*o.β) i * betaTerm o.c (-(i:ℝ)-o.δ) j

theorem amp_pos (ht : 0 < t) (i : ℕ) : 0 < o.amp t i :=
  mul_pos (mul_pos o.k_pos (R_pos (by linarith [o.B_mem.2]) ht i))
    (R_pos o.B_mem.1 o.c_pos i)

theorem D_pos (ht : 0 < t) (j i : ℕ) : 0 < o.D t j i :=
  mul_pos (o.amp_pos ht i) (div_pos (R_pos o.c_pos zero_lt_one j) (by positivity))

theorem P_pos (j i : ℕ) : 0 < o.P j i := o.D_pos (by linarith [o.positive]) _ _
theorem Q_pos (j i : ℕ) : 0 < o.Q j i := o.D_pos (by linarith [o.β_pos]) _ _

theorem E_sign {j i : ℕ} (hji : j ≤ i) : 0 < o.E j i := by
  have hh : (j:ℝ) ≤ i := by exact_mod_cast hji
  exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (o.amp_pos (by linarith [o.β_pos]) i))
    (div_neg_of_pos_of_neg (R_pos o.c_pos zero_lt_one j) (by linarith [o.δ_mem.1]))

theorem E_neg {j i : ℕ} (hji : i < j) : o.E j i < 0 := by
  have hh : (i:ℝ)+1 ≤ j := by exact_mod_cast hji
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (o.amp_pos (by linarith [o.β_pos]) i))
    (div_pos (R_pos o.c_pos zero_lt_one j) (by linarith [o.δ_mem.2]))

end Offsets

end Quench.Tower
end
