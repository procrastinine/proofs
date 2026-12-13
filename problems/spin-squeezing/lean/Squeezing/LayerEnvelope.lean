module

public import Squeezing.LayerPressure

@[expose] public section

/-!
# A finite-volume bound on every spin multiplicity

We evaluate a tilted charge trace exactly in the product basis.
Selecting the top level of one spin sector gives its upper bound.
Conversely completing a square in the same trace gives a lower bound
on the whole partition function, up to a factor $N+1$.
-/

noncomputable section
namespace Squeezing.Layer.Thermal

variable {n j : ℕ} {u v m : ℝ}

def radius (n j : ℕ) := (j:ℝ) / volume n

def density (n j : ℕ) := spin j / volume n^2

def bare (n : ℕ) (u : ℝ) (j : ℕ) :=
  copies n j * Real.exp (u*spin j/volume n)

def total (n : ℕ) (u : ℝ) :=
  ∑ j ∈ Finset.range (n+1), bare n u j

theorem radius_bound (hn : 0 < n) (hj : j ∈ Finset.range (n+1)) :
    radius n j ∈ Set.Icc (0:ℝ) (1/2) := by
  have h := volume_pos hn
  have he : (j:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [Set.mem_Icc,radius,div_le_iff₀ h]
  exact ⟨by positivity,by unfold volume; linarith⟩

theorem density_eq (hn : 0 < n) (j : ℕ) :
    density n j = radius n j ^ 2 + radius n j / volume n := by
  have h := volume_pos hn
  rw [density,radius,spin]
  field_simp

theorem density_bound (hn : 0 < n) (hj : j ∈ Finset.range (n+1)) :
    density n j ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨h₀,h₁⟩ := radius_bound hn hj
  have h := volume_pos hn
  have he : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ht : radius n j / volume n ≤ 1/2 := by
    rw [div_le_iff₀ h,volume]; linarith
  rw [density_eq hn]
  exact ⟨by positivity,by nlinarith⟩

theorem spin_bound (hn : 0 < n) (hj : j ∈ Finset.range (n+1)) :
    0 ≤ spin j / volume n ∧ spin j / volume n ≤ volume n := by
  have h := volume_pos hn
  have he := (density_bound hn hj).2
  rw [density,div_le_iff₀ (by positivity)] at he
  exact ⟨by unfold spin; positivity,(div_le_iff₀ h).mpr (by linarith)⟩

theorem bare_nonneg (n : ℕ) (u : ℝ) (j : ℕ) : 0 ≤ bare n u j :=
  mul_nonneg (copies_nonneg n j) (Real.exp_pos _).le

theorem mgf (n : ℕ) (t : ℝ) :
    (∑ i : Index n, Real.exp (2*t*axial i)) =
      Real.exp (volume n * Real.log (2*Real.cosh t)) := by
  have hu : 0 < 2*Real.cosh t := mul_pos (by norm_num) (Real.cosh_pos t)
  have hh := (levels n).binomial (2*t)
  have he (i : Index n) : Real.exp (2*t*axial i) =
      Real.exp (2*t*((levels n).m i-((2*n:ℕ):ℝ)/2)) * Real.exp (((2*n:ℕ):ℝ)*t) := by
    rw [←Real.exp_add,axial]
    congr 1
    ring
  simp_rw [he]
  rw [←Finset.sum_mul,hh,←volume_cast,Real.exp_nat_mul,Real.exp_nat_mul,
    Real.exp_log hu,←mul_pow]
  congr 1
  rw [add_mul,one_mul,←Real.exp_add,Real.cosh_eq,show -(2*t)+t = -t by ring]
  ring

theorem copies_bound (n j : ℕ) (t : ℝ) :
    copies n j * Real.exp (2*t*j) ≤ Real.exp (volume n * Real.log (2*Real.cosh t)) := by
  rw [←mgf]
  have hj : (j:ℤ) ∈ charges j := by rw [charges,Finset.mem_Icc]; omega
  have he (i : Index n) (hi : i ∈ row n j j) :
      Real.exp (2*t*axial i) = Real.exp (2*t*j) := by rw [(row_mem.mp hi).2,Int.cast_natCast]
  have ht := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun i : Index n =>
    Real.exp (2*t*axial i)) (Finset.subset_univ (row n j j)) (fun _ _ _ => (Real.exp_pos _).le)
  rw [Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul,row_count n j j hj] at ht
  exact ht

theorem bare_bound (hn : 0 < n) (hu : 0 < u) (hj : j ∈ Finset.range (n+1)) :
    bare n u j ≤ Real.exp (volume n * pressure u (radius n j) + u/2) := by
  let s := radius n j
  have h := volume_pos hn
  have he : u*spin j/volume n = 2*(u*s)*j + (-volume n*u*s^2 + u*s) := by
    unfold spin s radius
    field_simp
    ring
  rw [bare,he,Real.exp_add,←mul_assoc]
  apply (mul_le_mul_of_nonneg_right (copies_bound n j (u*s)) (Real.exp_pos _).le).trans
  rw [←Real.exp_add,Real.exp_le_exp,pressure]
  have hh : s ≤ 1/2 := (radius_bound hn hj).2
  change _ ≤ volume n*(Real.log (2*Real.cosh (u*s)) - u*s^2) + u/2
  linarith only [mul_le_mul_of_nonneg_left hh hu.le]

theorem trace_bound (hn : 0 < n) (u : ℝ) :
    (∑ i : Index n, Real.exp (u*radial i/volume n)) ≤ (volume n+1)*total n u := by
  rw [decompose n (fun C _ => Real.exp (u*C/volume n)),total,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have h := (radius_bound hn hj).2
  rw [radius,div_le_iff₀ (volume_pos hn)] at h
  rw [Finset.sum_const,nsmul_eq_mul,charge_count,bare]
  push_cast
  have hc := copies_nonneg n j
  linear_combination (2*copies n j*Real.exp (u*spin j/volume n))*h

theorem total_bound (hn : 0 < n) (hu : 0 < u) (m : ℝ) :
    Real.exp (volume n * pressure u m) ≤ (volume n+1)*total n u := by
  have h := volume_pos hn
  apply le_trans _ (trace_bound hn u)
  rw [pressure,mul_sub,sub_eq_add_neg,Real.exp_add,←mgf,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [←Real.exp_add,Real.exp_le_exp,le_div_iff₀ h]
  have hc : axial i ^ 2 ≤ radial i := by linarith [radial_ge i,abs_nonneg (axial i)]
  linear_combination u*hc + u*sq_nonneg (axial i - volume n*m)

theorem total_pos (hn : 0 < n) (u : ℝ) : 0 < total n u := by
  have h := volume_pos hn
  have hu : 0 < ∑ i : Index n, Real.exp (u*radial i/volume n) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  exact pos_of_mul_pos_right (hu.trans_le (trace_bound hn u)) (by positivity)

theorem compare_bare (hn : 0 < n) (hj : j ∈ Finset.range (n+1)) (u v : ℝ) :
    bare n v j ≤ bare n u j * Real.exp (volume n * |v-u|) := by
  rw [bare,bare,mul_assoc,←Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (copies_nonneg n j)
  rw [Real.exp_le_exp]
  obtain ⟨hl,hh⟩ := spin_bound hn hj
  linear_combination spin j/volume n*le_abs_self (v-u) + |v-u| * hh

theorem finite_bound (hn : 0 < n) (hj : j ∈ Finset.range (n+1))
    (hu : 0 < u) {δ : ℝ} (hd : pressure u (radius n j) + δ ≤ pressure u m) (v : ℝ) :
    bare n v j ≤ (volume n+1)*Real.exp (u/2 + volume n*(2*|v-u|-δ))*total n v := by
  have ht : total n u ≤ total n v*Real.exp (volume n * |v-u|) := by
    rw [total,total,Finset.sum_mul,abs_sub_comm v]
    exact Finset.sum_le_sum fun j hj => compare_bare hn hj v u
  have h := volume_pos hn
  have hl := (total_bound hn hu m).trans (mul_le_mul_of_nonneg_left ht (by positivity))
  have he := (compare_bare hn hj u v).trans
    (mul_le_mul_of_nonneg_right (bare_bound hn hu hj) (Real.exp_pos _).le)
  apply le_trans he
  have hb := mul_le_mul_of_nonneg_left hl
    (Real.exp_pos (u/2 + volume n*(|v-u|-δ))).le
  rw [←Real.exp_add] at hb
  apply le_trans _ (hb.trans_eq ?_)
  · rw [←Real.exp_add,Real.exp_le_exp]
    linear_combination volume n*hd
  · rw [show u/2 + volume n*(2*|v-u|-δ) =
       (u/2 + volume n*(|v-u|-δ)) + volume n*|v-u| by ring,Real.exp_add (u/2 + volume n*(|v-u|-δ)) (volume n*|v-u|)]
    ring

end Squeezing.Layer.Thermal
