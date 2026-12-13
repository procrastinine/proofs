module

public import Squeezing.WaveQuantumHPSite

@[expose] public section

/-!
# Large local occupations in a state of the whole array
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset

namespace Spin
open scoped InnerProductSpace ENNReal
open Complex (I)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ι : Type*} {e : HilbertBasis (Config ι) ℂ E}
variable {A B : Observable ι ℂ} {X Y : E →L[ℂ] E} {K : ℝ}

namespace HP
variable {i j : ι} {α β : ℕ → ℕ} {f g : ℕ → ℝ} {M : ℕ}

variable {u v : Config ι → ℂ} {a b L R : ℝ} {k r : ℕ}

def addQuanta (i : ι) (k : ℕ) (m : Config ι) := replace i m (m i+k)

theorem addQuanta_inj (i : ι) (k : ℕ) : Function.Injective (addQuanta i k) := by
  intro m n he
  have hi := congrFun he i
  simp only [addQuanta,replace_at,add_left_inj] at hi
  funext j
  by_cases hj : i=j
  · exact hj ▸ hi
  have hh := congrFun he j
  rwa [addQuanta,addQuanta,replace_other hj,replace_other hj] at hh

theorem local_creation (i : ι) (k : ℕ) (v : Config ι → ℂ) (m : Config ι) :
    (m i+1:ℝ)^k*‖v m‖^2 ≤ ‖(create i^k) v (addQuanta i k m)‖^2 := by
  rw [create,←map_pow,addQuanta,onSite_apply,strand_replace,replace_at]
  simpa only [strand_at] using creation_weight k (m i) (strand i m v)

theorem local_moment (h : Limited ((create i^k) v) (L^k)) (S : Finset (Config ι)) :
    ∑ m ∈ S, (m i+1:ℝ)^k*‖v m‖^2 ≤ (L^k)^2 := by
  classical
  apply le_trans _ (h (S.image (addQuanta i k)))
  rw [sum_image (addQuanta_inj i k).injOn]
  exact sum_le_sum fun m _ => local_creation i k v m

theorem local_tail (hR : 0 < R) (h : Limited ((create i^(k+r)) v) (L^(k+r)))
    (S : Finset (Config ι)) :
    ∑ m ∈ S with R/2 ≤ (m i:ℝ), (m i+1:ℝ)^r*‖v m‖^2 ≤
      (2*L^2/R)^k*(L^2)^r := by
  apply (mul_le_mul_iff_right₀ (pow_pos (by positivity : 0 < R/2) k)).mp
  rw [←mul_assoc,←mul_pow,show R/2*(2*L^2/R)=L^2 by field_simp,←pow_add,
    pow_right_comm,mul_sum]
  apply le_trans _ (local_moment h S)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun m : Config ι => R/2 ≤ (m i:ℝ)) S) (fun _ _ _ => by positivity))
  apply sum_le_sum
  intro m hm
  rw [pow_add,mul_assoc]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    ((mem_filter.mp hm).2.trans (le_add_of_nonneg_right zero_le_one)) _) (by positivity)

theorem local_rare (hR : 0 < R) (h : Limited ((create i^k) v) ((Real.sqrt R/4)^k))
    (S : Finset (Config ι)) :
    ∑ m ∈ S with R/2 ≤ (m i:ℝ), ‖v m‖^2 ≤ (1/8:ℝ)^k := by
  have hh := local_tail (r:=0) (k:=k) (L:=Real.sqrt R/4) hR h S
  rw [div_pow (Real.sqrt R) 4 2,Real.sq_sqrt hR.le,show 2*(R/4^2)/R=1/8 by field_simp; ring] at hh
  simpa using hh

def tailNorm (R L : ℝ) (k : ℕ) := (2*L^2/R)^k*L^2

def tail (i : ι) (R : ℝ) (v : Config ι → ℂ) (m : Config ι) :=
  if R/2 ≤ (m i:ℝ) then (m i+1:ℝ)*‖v m‖ else 0

theorem tail_pos (i : ι) (R : ℝ) (v : Config ι → ℂ) (m : Config ι) : 0 ≤ tail i R v m := by
  unfold tail
  split <;> positivity

theorem tail_limited (hR : 0 < R) (h : Limited ((create i^(2*k+2)) v) (L^(2*k+2))) :
    Limited (fun m => (tail i R v m : ℂ)) (tailNorm R L k) := by
  intro S
  have hh := local_tail (k:=2*k) (r:=2) hR h S
  rw [sum_filter,mul_comm 2 k,pow_mul] at hh
  rw [tailNorm,mul_pow]
  apply le_trans _ hh
  apply sum_le_sum
  intro m _
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,tail]
  split
  · rw [mul_pow]
  simp

end HP
end Spin
end Squeezing.WaveQuantum
