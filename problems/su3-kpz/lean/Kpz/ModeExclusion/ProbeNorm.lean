import Kpz.ModeExclusion.MarkPulse

/-! # Uniform norm control on the measured Wick probe -/

noncomputable section
open Matrix Finset Filter Topology Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Fibre Kpz.Setting
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ModeExclusion.Microscopic

variable {d : ℕ} [NeZero d] {q r : Matrix (Fin d) (Fin d) ℂ} {x y : ℤ} {v w : Hs d}


lemma Last.sum {I : Type*} {f : I → Hs d} {s : Finset I}
    (h : ∀ i ∈ s, Last x (f i)) : Last x (∑ i ∈ s, f i) := by
  intro z hz
  rw [←inner_ew_left,inner_sum] at hz
  obtain ⟨i,hi,he⟩ := exists_ne_zero_of_sum_ne_zero hz
  exact h i hi z (by rwa [←inner_ew_left])

lemma Last.add (hv : Last x v) (hw : Last x w) : Last x (v+w) := by
  intro z hz
  rw [lp.coeFn_add,Pi.add_apply] at hz
  by_cases h : v z = 0
  · exact hw z (by simpa [h] using hz)
  · exact hv z h

lemma Last.smul (c : ℂ) (hv : Last x v) : Last x (c • v) := by
  intro z hz
  rw [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul] at hz
  exact hv z (right_ne_zero_of_mul hz)

def diagPair (q : Matrix (Fin d) (Fin d) ℂ) (b : ℤ) (j : ℕ) :=
  qv (centerSquare q) (b+j) + (2:ℂ) • pairs q b j

lemma last_diagPair (hh : qᴴ = q) (ht : trace q = 0) (b : ℤ) (j : ℕ) :
    Last (b+j) (diagPair q b j) :=
  (last_spin (trace_centerSquare hh) _).add
    (Last.smul (2:ℂ) (Last.sum fun i hi => last_pair ht (by have := mem_range.mp hi;omega)))

lemma norm_pairs (hh : qᴴ = q) (ht : trace q = 0) (hn : chi q = 1) (b : ℤ) (j : ℕ) :
    ‖pairs q b j‖^2 = j := by
  have h (i : ℕ) (hi : i ∈ range j) := spin_past q (show b+i < b+j by have := mem_range.mp hi;omega)
  rw [pairs,norm_sum_sq_orth]
  · have he (i : ℕ) (hi : i ∈ range j) : ‖fresh q (b+j) (qv q (b+i))‖^2 = 1 := by
      rw [@norm_sq_eq_re_inner ℂ,fresh_inner (h _ hi) (h _ hi),
        inner_qv_qv_self hh,inner_qv_qv_self hh,hn]
      simp
    simp only [sum_congr rfl he,sum_const,card_range,nsmul_eq_mul,mul_one]
  · intro i hi k hk hik
    rw [fresh_inner (h i hi) (h k hk),Rows.inner_qv_qv hh ht (b+i) (b+k),
      ite_eq_right (by omega),mul_zero]

def bound (q : Matrix (Fin d) (Fin d) ℂ) := 2*‖qv (centerSquare q) 0‖^2+8

lemma diagPair_le (hh : qᴴ = q) (ht : trace q = 0) (hn : chi q = 1)
    (b : ℤ) {j m : ℕ} (hj : j < m) :
    ‖diagPair q b j‖^2 ≤ m * bound q := by
  rw [diagPair,bound]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  have h : qv (centerSquare q) (b+j) = Sh (b+j) (qv (centerSquare q) 0) := by rw [Sh_qv,zero_add]
  rw [h,LinearIsometryEquiv.norm_map,norm_smul,Complex.norm_ofNat]
  have h₁ : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have h₂ : (j:ℝ) ≤ m := by exact_mod_cast hj.le
  nlinarith only [h₂,mul_le_mul_of_nonneg_right h₁ (sq_nonneg ‖qv (centerSquare q) 0‖),
    sq_nonneg (‖qv (centerSquare q) 0‖ - 2*‖pairs q b j‖),norm_pairs hh ht hn b j]

lemma wick_le (hh : qᴴ = q) (ht : trace q = 0) (hn : chi q = 1) (b : ℤ) (m : ℕ) :
    ‖wick q b m‖^2 ≤ bound q := by
  rw [wick_expand]
  change ‖(m:ℂ)⁻¹ • ∑ j ∈ range m,diagPair q b j‖^2 ≤ _
  rw [norm_smul,mul_pow,norm_inv,Complex.norm_natCast,norm_sum_sq_orth]
  · have hs := sum_le_sum (s:=range m) (fun j hj => diagPair_le hh ht hn b (mem_range.mp hj))
    rw [sum_const,card_range,nsmul_eq_mul] at hs
    refine (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans ?_
    by_cases hm : m = 0
    · simp only [hm,Nat.cast_zero,zero_mul,mul_zero,bound];positivity
    have hm' : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    field_simp
    exact le_rfl
  · exact fun i _ j _ hij => (last_diagPair hh ht b i).orthogonal
      (last_diagPair hh ht b j) (by omega)

lemma wick_disjoint (hh : qᴴ = q) (ht : trace q = 0) {i j : ℕ} (hij : i ≠ j) (m : ℕ) :
    ⟪wick q (↑(i*m):ℤ) m,wick q (↑(j*m):ℤ) m⟫_ℂ = 0 := by
  rw [wick_expand,wick_expand,inner_smul_left,inner_smul_right,sum_inner,sum_eq_zero,mul_zero,mul_zero]
  intro k hk
  rw [inner_sum]
  refine sum_eq_zero fun l hl => (last_diagPair hh ht (↑(i*m):ℤ) k).orthogonal
    (last_diagPair hh ht (↑(j*m):ℤ) l) ?_
  have hk' := mem_range.mp hk
  have hl' := mem_range.mp hl
  rcases lt_or_gt_of_ne hij with h|h
  · have he := Nat.mul_le_mul_right m (show i+1 ≤ j by omega)
    rw [Nat.succ_mul] at he
    omega
  · have he := Nat.mul_le_mul_right m (show j+1 ≤ i by omega)
    rw [Nat.succ_mul] at he
    omega

theorem norm_probe (hh : qᴴ = q) (ht : trace q = 0) (hn : chi q = 1) (N M : ℕ) :
    ‖probe q N M‖^2 ≤ bound q := by
  rw [probe,norm_smul,mul_pow,norm_inv,Complex.norm_real,Real.norm_eq_abs,inv_pow,sq_abs,
    Real.sq_sqrt (by positivity),norm_sum_sq_orth _ _ (fun _ _ _ _ h => wick_disjoint hh ht h _)]
  have h := sum_le_sum (s:=range M) (fun j _ => wick_le hh ht hn (↑(j*N^2):ℤ) (N^2))
  rw [sum_const,card_range,nsmul_eq_mul] at h
  refine (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ (M:ℝ)⁻¹)).trans ?_
  by_cases hm : M = 0
  · simp only [hm,Nat.cast_zero,zero_mul,mul_zero,bound];positivity
  rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hm)]

end Kpz.ModeExclusion.Microscopic
