module

public import Squeezing.WaveQuantumLadder

@[expose] public section

/-!
# Counting configurations outside the local vacuum
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset

open scoped InnerProductSpace
variable {ι : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

abbrev Config (ι : Type*) := ι → ℕ
abbrev Observable (ι : Type*) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  Module.End ℂ (Config ι → H)

def raise (i : ι) (x : Config ι) : Config ι := by
  classical
  exact Function.update x i (x i+1)

def lower (i : ι) (x : Config ι) : Config ι := by
  classical
  exact Function.update x i (x i-1)

theorem raise_at (i : ι) (x : Config ι) : raise i x i = x i+1 := by
  simp [raise]

theorem lower_at (i : ι) (x : Config ι) : lower i x i = x i-1 := by
  simp [lower]

theorem raise_lower (i : ι) (x : Config ι) (hx : 0 < x i) : raise i (lower i x) = x := by
  classical
  rw [raise,lower_at,Nat.sub_add_cancel hx]
  simp [lower]

def annihilate (i : ι) : Observable ι H where
  toFun w x := (Real.sqrt (x i+1):ℂ) • w (raise i x)
  map_add' u v := by funext x; simp [smul_add]
  map_smul' z v := by funext x; simp [smul_comm z]

theorem annihilate_apply (i : ι) (v : Config ι → H) (x : Config ι) :
    annihilate i v x = (Real.sqrt (x i+1):ℂ) • v (raise i x) := rfl

def initial (w : H) (x : Config ι) : H := by
  classical
  exact if x = 0 then w else 0

theorem annihilate_initial (i : ι) (w : H) :
    annihilate i (initial w) = 0 := by
  funext x
  have hz : raise i x ≠ 0 := by
    intro he
    have hh := congrFun he i
    simp [raise_at] at hh
  simp [annihilate_apply,initial,hz]

def active (i : ι) : Observable ι H where
  toFun v x := if 0 < x i then v x else 0
  map_add' u v := by funext x; simp; split <;> simp
  map_smul' z v := by funext x; simp [smul_ite]

theorem active_initial (i : ι) (w : H) : active i (initial w) = 0 := by
  classical
  funext x
  by_cases he : x = 0
  · subst x
    simp [active]
  simp [active,initial,he]

def Limited (v : Config ι → H) (a : ℝ) : Prop :=
  ∀ s : Finset (Config ι), ∑ x ∈ s, ‖v x‖^2 ≤ a^2

structure Excitation (i : ι) (v : Config ι → H) (a : ℝ) : Prop where
  positive : 0 ≤ a
  bound : ∀ s : Finset (Config ι), ∑ x ∈ s with 0 < x i, ‖v x‖^2 ≤ a^2

variable {i : ι} {A : Observable ι H} {w : H} {a : ℝ}

theorem excitation_project (ha : 0 ≤ a)
    (h : Limited (bracket (active i) A (initial w)) a) :
    Excitation i (A (initial w)) a := by
  refine ⟨ha,?_⟩
  intro s
  rw [bracket,LinearMap.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,active_initial,
    map_zero,sub_zero] at h
  apply le_trans _ (h s)
  rw [sum_filter]
  apply sum_le_sum
  intro x _
  change _ ≤ ‖if 0 < x i then A (initial w) x else 0‖^2
  split <;> simp

theorem excitation_ladder (ha : 0 ≤ a)
    (h : Limited (bracket (annihilate i) A (initial w)) a) :
    Excitation i (A (initial w)) a := by
  classical
  refine ⟨ha,?_⟩
  intro s
  rw [bracket,LinearMap.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,annihilate_initial,
    map_zero,sub_zero] at h
  apply le_trans _ (h ((s.filter fun x => 0 < x i).image (lower i)))
  rw [sum_image (by
    intro x hx y hy he
    exact (raise_lower i x (mem_filter.mp hx).2).symm.trans
      ((congrArg (raise i) he).trans (raise_lower i y (mem_filter.mp hy).2)))]
  apply sum_le_sum
  intro x hx
  have hp := (mem_filter.mp hx).2
  rw [annihilate_apply,raise_lower _ _ hp,norm_smul,mul_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by positivity)]
  exact le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_left (Nat.cast_nonneg _))

end Squeezing.WaveQuantum
