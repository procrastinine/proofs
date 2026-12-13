module

public import Squeezing.WaveLocalizationEnergy

@[expose] public section

/-!
# The two components of a Hamiltonian wave
-/

noncomputable section
namespace Squeezing.WaveLocalization
open Finset

namespace Pair
open scoped InnerProductSpace
variable {ι : Type*} [Fintype ι]

def y : Vectors (ι ⊕ ι) →L[ℝ] Vectors ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (fun i => v (.inl i))
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

def z : Vectors (ι ⊕ ι) →L[ℝ] Vectors ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (fun i => v (.inr i))
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

def join (u v : Vectors ι) : Vectors (ι ⊕ ι) :=
  WithLp.toLp 2 (Sum.elim (fun i => u i) (fun i => v i))

omit [Fintype ι] in
@[simp] theorem join_left (u v : Vectors ι) (i : ι) : join u v (.inl i) = u i := rfl

omit [Fintype ι] in
@[simp] theorem join_right (u v : Vectors ι) (i : ι) : join u v (.inr i) = v i := rfl

@[simp] theorem y_join (u v : Vectors ι) : y (join u v) = u := rfl

@[simp] theorem z_join (u v : Vectors ι) : z (join u v) = v := rfl

@[simp] theorem join_y_z (v : Vectors (ι ⊕ ι)) : join (y v) (z v) = v := by
  apply PiLp.ext
  rintro (i|i) <;> rfl

omit [Fintype ι] in
theorem join_add (u v u' v' : Vectors ι) : join (u+u') (v+v') = join u v + join u' v' := by
  apply PiLp.ext
  rintro (i|i) <;> rfl

omit [Fintype ι] in
theorem join_smul (u v : Vectors ι) (a : ℝ) : join (a • u) (a • v) = a • join u v := by
  apply PiLp.ext
  rintro (i|i) <;> rfl

theorem inner_split (u v : Vectors (ι ⊕ ι)) :
    ⟪u,v⟫_ℝ = ⟪y u,y v⟫_ℝ + ⟪z u,z v⟫_ℝ := by
  rw [PiLp.inner_apply,PiLp.inner_apply,PiLp.inner_apply,Fintype.sum_sum_type]
  rfl

theorem norm_split (u : Vectors (ι ⊕ ι)) : ‖u‖^2 = ‖y u‖^2+‖z u‖^2 := by
  simpa only [real_inner_self_eq_norm_sq] using inner_split u u

theorem norm_join (u v : Vectors ι) : ‖join u v‖^2 = ‖u‖^2+‖v‖^2 := norm_split _

theorem norm_y (u : Vectors (ι ⊕ ι)) : ‖y u‖ ≤ ‖u‖ := by
  rw [←sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),norm_split]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem norm_z (u : Vectors (ι ⊕ ι)) : ‖z u‖ ≤ ‖u‖ := by
  rw [←sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),norm_split]
  exact le_add_of_nonneg_left (sq_nonneg _)

omit [Fintype ι] in
theorem unit_y (i : ι) : unit (.inl i : ι ⊕ ι) = join (unit i) 0 := by
  classical
  apply PiLp.ext
  rintro (j|j) <;> simp [unit,PiLp.single_apply]

omit [Fintype ι] in
theorem unit_z (i : ι) : unit (.inr i : ι ⊕ ι) = join 0 (unit i) := by
  classical
  apply PiLp.ext
  rintro (j|j) <;> simp [unit,PiLp.single_apply]

def linear {α : Type*} [Fintype α]
    (F G : Vectors α →L[ℝ] Vectors ι) : Vectors α →L[ℝ] Vectors (ι ⊕ ι) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => join (F v) (G v)
      map_add' := by intro u v; rw [map_add,map_add,join_add]
      map_smul' := by intro a v; rw [map_smul,map_smul,join_smul]; rfl }

def generator (C L : Operator ι) : Operator (ι ⊕ ι) :=
  linear (C.comp z) (-(L.comp y))

def energy (C L : Operator ι) : Operator (ι ⊕ ι) :=
  linear (L.comp y) (C.comp z)

def rotation (ι : Type*) [Fintype ι] : Operator (ι ⊕ ι) := linear z (-y)

theorem generator_apply (C L : Operator ι) (v : Vectors (ι ⊕ ι)) :
    generator C L v = join (C (z v)) (-(L (y v))) := rfl

theorem energy_apply (C L : Operator ι) (v : Vectors (ι ⊕ ι)) :
    energy C L v = join (L (y v)) (C (z v)) := rfl

theorem rotation_apply (v : Vectors (ι ⊕ ι)) :
    rotation ι v = join (z v) (-(y v)) := rfl

theorem factor (C L : Operator ι) : generator C L = rotation ι * energy C L := rfl

theorem rotation_skew (v : Vectors (ι ⊕ ι)) : ⟪v,rotation ι v⟫_ℝ = 0 := by
  rw [inner_split,rotation_apply,y_join,z_join,inner_neg_right,real_inner_comm (z v),
    add_neg_cancel]

theorem rotation_norm (v : Vectors (ι ⊕ ι)) : ‖rotation ι v‖ = ‖v‖ := by
  rw [←sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),rotation_apply,norm_join,
    norm_neg,norm_split v,add_comm]

variable {C L : Operator ι} {M t : ℝ}

theorem energy_positive (hC : C.IsPositive) (hL : L.IsPositive) : (energy C L).IsPositive := by
  refine ⟨?_,?_⟩
  · intro u v
    change ⟪energy C L u,v⟫_ℝ = ⟪u,energy C L v⟫_ℝ
    rw [inner_split,inner_split u,energy_apply,energy_apply,y_join,y_join,z_join,z_join,
      hL.inner_left_eq_inner_right,hC.inner_left_eq_inner_right]
  intro u
  change 0 ≤ ⟪energy C L u,u⟫_ℝ
  rw [inner_split,energy_apply,y_join,z_join]
  exact add_nonneg (hL.inner_nonneg_left _) (hC.inner_nonneg_left _)

theorem energy_norm (hC : ‖C‖ ≤ M) (hL : ‖L‖ ≤ M) : ‖energy C L‖ ≤ M := by
  have hM := (norm_nonneg _).trans hC
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro v
  rw [←sq_le_sq₀ (norm_nonneg _) (by positivity),energy_apply,norm_join,mul_pow,
    norm_split,mul_add,←mul_pow,←mul_pow]
  exact add_le_add
    (pow_le_pow_left₀ (norm_nonneg _)
      ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))) _)
    (pow_le_pow_left₀ (norm_nonneg _)
      ((C.le_opNorm _).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))) _)

theorem stable (hC : C.IsPositive) (hL : L.IsPositive) (hC' : ‖C‖ ≤ M)
    (hL' : ‖L‖ ≤ M) (hm : 0 < M) (ht : 0 ≤ t) :
    ‖wave (generator C L) t‖ ≤ 1+M*t := by
  rw [factor]
  exact hamiltonian_stability (J:=rotation ι) (energy_positive hC hL) rotation_skew
    (fun v => (rotation_norm v).le) (energy_norm hC' hL') hm ht

theorem conserved (hC : C.IsPositive) (hL : L.IsPositive)
    (v : Vectors (ι ⊕ ι)) (t : ℝ) :
    let u := wave (generator C L) t v
    ⟪L (y u),y u⟫_ℝ + ⟪C (z u),z u⟫_ℝ =
      ⟪L (y v),y v⟫_ℝ + ⟪C (z v),z v⟫_ℝ := by
  have hh := energy_conserved (A:=generator C L) (energy_positive hC hL)
    (fun u => rotation_skew (energy C L u)) v t
  rw [inner_split,inner_split (energy C L v),energy_apply,energy_apply,
    y_join,y_join,z_join,z_join] at hh
  exact hh

theorem generator_y (C L : Operator ι) (v : Vectors (ι ⊕ ι)) :
    y (generator C L v) = C (z v) := rfl

theorem generator_z (C L : Operator ι) (v : Vectors (ι ⊕ ι)) :
    z (generator C L v) = -(L (y v)) := rfl

theorem y_derivative (C L : Operator ι) (v : Vectors (ι ⊕ ι)) (t : ℝ) :
    HasDerivAt (fun s => y (wave (generator C L) s v))
      (C (z (wave (generator C L) t v))) t := by
  rw [←generator_y]
  exact (y (ι:=ι)).hasFDerivAt.comp_hasDerivAt t (wave_derivative (generator C L) v t)

theorem z_derivative (C L : Operator ι) (v : Vectors (ι ⊕ ι)) (t : ℝ) :
    HasDerivAt (fun s => z (wave (generator C L) s v))
      (-(L (y (wave (generator C L) t v)))) t := by
  rw [←generator_z]
  exact (z (ι:=ι)).hasFDerivAt.comp_hasDerivAt t (wave_derivative (generator C L) v t)

end Pair
end Squeezing.WaveLocalization
