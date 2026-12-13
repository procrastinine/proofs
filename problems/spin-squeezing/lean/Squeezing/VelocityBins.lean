module

public import Squeezing.VelocityBlocks

@[expose] public section

/-!
# A thermal product estimate from an energy cutoff

With bins of width R we retain the three block diagonals of U joining
equal or adjacent bins. On each diagonal the ratio of Gibbs weights
is at most exp(2 β R). All other transitions have energy gap at least R.
-/

noncomputable section
namespace Squeezing.Velocity
open GuardHilbert TowerIdentity ChainOperators Ward HybridGibbs Conjecture
  QuarticThermal.Distance
open scoped InnerProductSpace

variable {N : ℕ} {H A U : Op N} {β R : ℝ}
  {ι : Type*} [Fintype ι] {b : OrthonormalBasis ι ℂ (Space N)} {E : ι → ℝ}

def bin (E : ι → ℝ) (R : ℝ) (i : ι) := ⌊E i/R⌋

omit [Fintype ι] in
theorem bin_lower (E : ι → ℝ) (hr : 0 < R) (i : ι) : bin E R i * R ≤ E i :=
  (le_div_iff₀ hr).mp (Int.floor_le _)

omit [Fintype ι] in
theorem bin_upper (E : ι → ℝ) (hr : 0 < R) (i : ι) : E i < (bin E R i + 1 : ℝ)*R :=
  (div_lt_iff₀ hr).mp (Int.lt_floor_add_one _)

omit [Fintype ι] in
theorem bin_gap (hr : 0 < R) {i j : ι}
    (hgap : ¬ |bin E R j-bin E R i| ≤ 1) : R ≤ |E j-E i| := by
  rw [abs_le] at hgap
  rcases le_total (bin E R i) (bin E R j) with hl|hl
  · have hh : (bin E R i:ℝ)+2 ≤ bin E R j := by exact_mod_cast
      (show bin E R i + 2 ≤ bin E R j by omega)
    refine le_trans ?_ (le_abs_self _)
    linarith only [bin_lower E hr j,bin_upper E hr i,mul_le_mul_of_nonneg_right hh hr.le]
  have hh : (bin E R j:ℝ)+2 ≤ bin E R i := by exact_mod_cast
    (show bin E R j + 2 ≤ bin E R i by omega)
  refine le_trans ?_ (neg_le_abs _)
  linarith only [bin_lower E hr i,bin_upper E hr j,mul_le_mul_of_nonneg_right hh hr.le]

def shift (b : OrthonormalBasis ι ℂ (Space N)) (E : ι → ℝ) (R : ℝ)
    (U : Op N) (d : ℤ) : Op N :=
  block b (fun i => bin E R i + d) (bin E R) U

def near (b : OrthonormalBasis ι ℂ (Space N)) (E : ι → ℝ) (R : ℝ) (U : Op N) :=
  shift b E R U (-1) + shift b E R U 0 + shift b E R U 1

def far (b : OrthonormalBasis ι ℂ (Space N)) (E : ι → ℝ) (R : ℝ) (U : Op N) :=
  U - near b E R U

theorem near_norm : ‖near b E R U‖ ≤ 3*‖U‖ := by
  have h (d : ℤ) : ‖shift b E R U d‖ ≤ ‖U‖ := block_norm _ _ _ _
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (h _) (h _))) (h _)).trans_eq (by ring))

theorem far_norm : ‖far b E R U‖ ≤ 4*‖U‖ := by
  refine (norm_sub_le _ _).trans ?_
  linarith only [near_norm (U:=U) (b:=b) (E:=E) (R:=R)]

theorem near_entry (U : Op N) (i j : ι) :
    inner ℂ (b j) (near b E R U (b i)) =
      if |bin E R j-bin E R i| ≤ 1 then inner ℂ (b j) (U (b i)) else 0 := by
  simp only [near,shift,add_apply,inner_add_right,block_entry,abs_le]
  split_ifs <;> first | omega | simp

theorem far_entry (U : Op N) (i j : ι) :
    inner ℂ (b j) (far b E R U (b i)) =
      if |bin E R j-bin E R i| ≤ 1 then 0 else inner ℂ (b j) (U (b i)) := by
  rw [far,sub_apply,inner_sub_right,near_entry]
  split <;> simp

theorem comm_entry (h : H.toLinearMap.IsSymmetric)
    (he : ∀ i, H (b i) = (E i:ℂ) • b i) (U : Op N) (i j : ι) :
    inner ℂ (b j) (comm H U (b i)) =
      ((E j-E i:ℝ):ℂ)*inner ℂ (b j) (U (b i)) := by
  change inner ℂ (b j) (H (U (b i)) - U (H (b i))) = _
  have hs : inner ℂ (H (b j)) (U (b i)) = inner ℂ (b j) (H (U (b i))) := h _ _
  rw [inner_sub_right,←hs,he,he,map_smul,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,Complex.ofReal_sub,sub_mul]

variable [Nonempty ι]

theorem entry_bound (he : ∀ i, H (b i) = (E i:ℂ) • b i)
    {q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hw : ∀ i j, q*‖inner ℂ (b j) (A (b i))‖ ≤ r*‖inner ℂ (b j) (U (b i))‖) :
    q * thermal H A β ≤ r * thermal H U β := by
  apply (sq_le_sq₀ (mul_nonneg hq thermal_nonneg) (mul_nonneg hr thermal_nonneg)).mp
  rw [mul_pow,mul_pow,thermal_basis he,thermal_basis he,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm (q^2),mul_left_comm (r^2),←b.sum_sq_norm_inner_right (A _),
    ←b.sum_sq_norm_inner_right (U _),Finset.mul_sum (a:=q^2),Finset.mul_sum (a:=r^2)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (law_pos E β i).le
  rw [←mul_pow,←mul_pow]
  exact pow_le_pow_left₀ (by positivity) (hw i j) 2

theorem near_thermal (he : ∀ i, H (b i) = (E i:ℂ) • b i) :
    thermal H (near b E R U) β ≤ thermal H U β := by
  have hh := entry_bound (β:=β) (A:=near b E R U) (U:=U) he zero_le_one zero_le_one
  simpa only [one_mul] using hh (by
    intro i j
    rw [near_entry]
    split <;> simp)

theorem far_thermal (h : H.toLinearMap.IsSymmetric)
    (he : ∀ i, H (b i) = (E i:ℂ) • b i) (hr : 0 < R) :
    R * thermal H (far b E R U) β ≤ thermal H (comm H U) β := by
  nth_rw 1 [←one_mul (thermal H (comm H U) β)]
  apply entry_bound he hr.le zero_le_one
  intro i j
  rw [far_entry,comm_entry h he,one_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  split
  · simp; positivity
  rename_i hh
  exact mul_le_mul_of_nonneg_right (bin_gap hr hh) (norm_nonneg _)

theorem far_work (h : H.toLinearMap.IsSymmetric)
    (he : ∀ i, H (b i) = (E i:ℂ) • b i) :
    thermal H (comm H (far b E R U)) β ≤ thermal H (comm H U) β := by
  rw [←one_mul (thermal H (comm H _) β),←one_mul (thermal H (comm H U) β)]
  apply entry_bound he zero_le_one zero_le_one
  intro i j
  rw [comm_entry h he,comm_entry h he,far_entry]
  split <;> simp
  positivity

theorem shift_product (he : ∀ i, H (b i) = (E i:ℂ) • b i) (hr : 0 < R) (hβ : 0 ≤ β)
    {d : ℤ} (hd : d ≤ 1) :
    thermal H (A * shift b E R U d) β ≤ Real.exp (β*R) * ‖U‖ * thermal H A β := by
  let w := fun l : ℤ => Real.exp (-β*((l-d:ℤ):ℝ)*R) / partition E β
  have hz := partition_pos E β
  apply block_product _ _ he w (Real.exp_pos _).le (by intro; unfold w; positivity)
  · intro i
    unfold law boltzmann w
    rw [add_sub_cancel_right]
    apply div_le_div_of_nonneg_right _ hz.le
    rw [Real.exp_le_exp,mul_assoc]
    exact mul_le_mul_of_nonpos_left (bin_lower _ hr _) (neg_nonpos.mpr hβ)
  intro i
  unfold law boltzmann w
  rw [←mul_div_assoc,sq,←Real.exp_add,←Real.exp_add]
  apply div_le_div_of_nonneg_right _ hz.le
  rw [Real.exp_le_exp,Int.cast_sub]
  have hh : (d:ℝ) ≤ 1 := by exact_mod_cast hd
  have hw : E i ≤ (bin E R i - d : ℝ)*R + 2*R := by
    linarith only [bin_upper E hr i,mul_le_mul_of_nonneg_right hh hr.le]
  linarith only [mul_le_mul_of_nonneg_left hw hβ]

theorem near_product (h : H.toLinearMap.IsSymmetric)
    (he : ∀ i, H (b i) = (E i:ℂ) • b i) (hr : 0 < R) (hβ : 0 ≤ β) :
    thermal H (A * near b E R U) β ≤ 3 * Real.exp (β*R) * ‖U‖ * thermal H A β := by
  rw [near,mul_add,mul_add]
  have ht (d : ℤ) (hd : d ≤ 1) := shift_product (A:=A) (U:=U) he hr hβ hd
  exact (thermal_add h).trans ((add_le_add ((thermal_add h).trans
    (add_le_add (ht (-1) (by decide)) (ht 0 (by decide)))) (ht 1 le_rfl)).trans_eq (by ring))

theorem near_difference (he : ∀ i, H (b i) = (E i:ℂ) • b i) {V : Op N} :
    thermal H (near b E R U-near b E R V) β ≤ thermal H (U-V) β := by
  rw [←one_mul (thermal H (_-_) β),←one_mul (thermal H (U-V) β)]
  apply entry_bound he zero_le_one zero_le_one
  intro i j
  rw [sub_apply,sub_apply,inner_sub_right,inner_sub_right,near_entry,near_entry]
  split <;> simp

omit [Nonempty ι] in
theorem split_product (h : H.toLinearMap.IsSymmetric) (hr : 0 < R) (hβ : 0 ≤ β) (V : Op N) :
    thermal H (A*U) β ≤ 3 * Real.exp (β*R) * ‖V‖ * thermal H A β +
      ‖A‖ * (thermal H (U-V) β + thermal H (comm H U) β / R) := by
  obtain ⟨b,E,he⟩ := eigenbasis _ h
  have huv : A*U = A * near b E R V + A * ((near b E R U-near b E R V)+far b E R U) := by
    unfold far
    rw [←mul_add]
    congr 1
    abel
  rw [huv]
  refine (thermal_add h).trans (add_le_add (near_product h he hr hβ)
    ((thermal_mul h).trans (mul_le_mul_of_nonneg_left ((thermal_add h).trans
      (add_le_add (near_difference he) ?_)) (norm_nonneg _))))
  exact (le_div_iff₀' hr).mpr (far_thermal h he hr)

omit [Nonempty ι] in
theorem product_bound (h : H.toLinearMap.IsSymmetric) (hr : 0 < R) (hβ : 0 ≤ β) :
    thermal H (A*U) β ≤ 3 * Real.exp (β*R) * ‖U‖ * thermal H A β +
      ‖A‖ * (thermal H (comm H U) β / R) := by
  have hz : thermal H (0:Op N) β = 0 := by
    exact le_antisymm ((thermal_le_norm h).trans_eq norm_zero) thermal_nonneg
  simpa only [sub_self,hz,zero_add] using split_product (A:=A) (U:=U) (β:=β) h hr hβ U

end Squeezing.Velocity
