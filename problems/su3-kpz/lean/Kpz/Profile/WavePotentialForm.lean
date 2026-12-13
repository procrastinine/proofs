import Kpz.Profile.WaveComponents
import Kpz.Profile.WavePotential

/-!
# The potential as a quadratic form

The spectral projection at zero takes an auxiliary matrix to its scalar
part by irreducibility. On its orthogonal complement the potential lies
between one and two times a common scale. These estimates persist with
an arbitrary spectator space.
-/
noncomputable section
open Matrix
open scoped Kronecker
namespace Kpz.Profile.Casimir

open Kpz.CurrentBound Kpz.LaxFamily Kpz.Rows Kpz.Rows.Gate
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable {N d : ℕ} {S : Kpz.LaxFamily.Setting N d}
variable {A : Rep S.𝔤 α} {c c₀ W : ℝ}

lemma d_one (S : Kpz.LaxFamily.Setting N d) : 1 ≤ (d:ℝ) := by
  exact_mod_cast (show 1 ≤ d by have := S.two_le; omega)

lemma mode_upper [NeZero d] (hS : IsDefiningSU S) (hw : 0 < W)
    (hz : Zof A 2 c₀ * Zof A 2 c₀ = (W:ℂ) • 1) (i : Mode A) :
    value A i ≤ d*W^2 := by
  obtain ⟨Y,hc,hy⟩ := mode_unit_vector A i
  apply mode_bound (dimension_real S) hw (value_nonneg A i)
  rw [← mean_casimir hS hw hz hy hc]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (weight_nonneg _ _ _) (value_nonneg _ _)

lemma mode_gap (hS : IsDefiningSU S) (j : Mode A) (hj : value A j ≠ 0) :
    1/2 ≤ value A j := by
  obtain ⟨Y,hc,hy⟩ := mode_unit_vector A j
  have hg := eigenvalue_gap A hy hc (lt_of_le_of_ne (value_nonneg A j) (Ne.symm hj))
  rw [hS.Cadj (dimension_pos hS)] at hg
  have hd : 2 ≤ (d:ℝ) := by exact_mod_cast S.two_le
  linarith

lemma scalar_of_zero [Nonempty α] {Y : Matrix α α ℂ} (hc : A.cas Y = 0) :
    Y = ntr Y • 1 := by
  have h : A.cas Y = ((0:ℝ):ℂ) • Y := by rw [hc,Complex.ofReal_zero,zero_smul]
  have he := energy A h
  rw [zero_mul] at he
  have hz : ∀ b, adM (A.T b) Y = 0 := by
    intro b
    have h' := Finset.single_le_sum (f := fun a => hn (adM (A.T a) Y)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
    rw [he] at h'
    exact hn_eq_zero (by nlinarith)
  obtain ⟨z,hz⟩ := A.irred Y fun b => (sub_eq_zero.mp (hz b)).symm
  rw [hz,ntr_smul,ntr_one,mul_one]

variable (A)

lemma component_ntr (i : Mode A) (hi : value A i ≠ 0) (Y : Matrix α α ℂ) :
    ntr (component A i Y) = 0 := by
  have h : ntr (A.cas (component A i Y)) = 0 := by
    rw [casimir_eq,ntr_sum]
    exact Finset.sum_eq_zero fun _ _ => ntr_comm_zero _ _
  rw [component_eigen,ntr_smul] at h
  exact (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr hi)

lemma component_center [Nonempty α] (i : Mode A) (Y : Matrix α α ℂ) :
    component A i (Y - ntr Y • 1) =
      if value A i = 0 then 0 else component A i Y := by
  split
  next hi =>
    have he := component_eigen A i (Y - ntr Y • 1)
    rw [hi,Complex.ofReal_zero,zero_smul] at he
    rw [scalar_of_zero he]
    have hn := congrArg ntr (component_sum A (Y - ntr Y • 1))
    rw [ntr_sum,ntr_sub,ntr_smul,ntr_one,mul_one,sub_self,Finset.sum_eq_single i] at hn
    · rw [hn,zero_smul]
    · intro j _ hj
      exact component_ntr A j (fun h => hj (value_injective A (h.trans hi.symm))) _
    · simp
  next hi =>
    have he : A.cas (1 : Matrix α α ℂ) = ((0:ℝ):ℂ) • 1 := by simp [Rep.cas]
    rw [map_sub,map_smul,component_other A he (Ne.symm hi),smul_zero,sub_zero]

lemma component_mass (Y : Matrix α α ℂ) :
    ∑ j, hn (component A j Y)^2 = hn Y^2 := by
  have h := part_mass A (Y ⊗ₖ (1:Matrix (Fin 1) (Fin 1) ℂ))
  simpa only [part,liftLin_apply,liftL_kron,embedded_norm,Nat.cast_one,one_mul] using h

def auxiliaryForm (W : ℝ) (Y : Matrix α α ℂ) :=
  ∑ j, potential d W (value A j) * hn (component A j Y)^2

def jointForm (W : ℝ) (X : Matrix (α × β) (α × β) ℂ) :=
  ∑ j, potential d W (value A j) * hn (part A j X)^2

lemma joint_blocks (W : ℝ) (X : Matrix (α × β) (α × β) ℂ) :
    jointForm A W X = ∑ b, ∑ b', auxiliaryForm A W (blkM X b b') := by
  unfold jointForm auxiliaryForm
  simp only [part,liftLin_apply,hn_sq_liftL,Finset.mul_sum]
  exact sum3_rot _

variable {A}

lemma auxiliary_bounds [NeZero d] [Nonempty α] (hS : IsDefiningSU S) (hw : 0 < W)
    (hz : Zof A 2 c₀ * Zof A 2 c₀ = (W:ℂ) • 1) (Y : Matrix α α ℂ) :
    let r := potentialScale d W * hn (Y-ntr Y • 1)^2
    r ≤ auxiliaryForm A W Y ∧ auxiliaryForm A W Y ≤ 2*r := by
  dsimp only [auxiliaryForm]
  rw [← component_mass A (Y-ntr Y • 1),Finset.mul_sum,Finset.mul_sum]
  have h (j : Mode A) :
      let f := potentialScale d W * hn (component A j (Y-ntr Y • 1))^2
      let g := potential d W (value A j) * hn (component A j Y)^2
      f ≤ g ∧ g ≤ 2*f := by
    dsimp only
    rw [component_center]
    split
    next hj => simp [hj,hn]
    next hj =>
      have hp := lt_of_le_of_ne (value_nonneg A j) (Ne.symm hj)
      rw [← mul_assoc]
      exact ⟨mul_le_mul_of_nonneg_right (potential_lower (d_one S) hw hp) (sq_nonneg _),
        mul_le_mul_of_nonneg_right (potential_upper (d_one S) hw hp.le
          (mode_upper hS hw hz j)) (sq_nonneg _)⟩
  exact ⟨Finset.sum_le_sum fun i _ => (h i).1,Finset.sum_le_sum fun i _ => (h i).2⟩

lemma center_block (X : Matrix (α × β) (α × β) ℂ) (b b' : β) :
    blkM (X - siteHom α β (ptrA X)) b b' = blkM X b b' - ntr (blkM X b b') • 1 := by
  rw [blkM_sub]
  congr 1
  ext i j
  simp only [blkM,Matrix.of_apply,siteHom_apply,kronecker_apply,ptrA,ntr,trace,diag_apply,
    Matrix.smul_apply,smul_eq_mul]
  ring

theorem joint_bounds [NeZero d] [Nonempty α] (hS : IsDefiningSU S) (hw : 0 < W)
    (hz : Zof A 2 c₀ * Zof A 2 c₀ = (W:ℂ) • 1) (X : Matrix (α × β) (α × β) ℂ) :
    let r := potentialScale d W * hn (X - siteHom α β (ptrA X))^2
    r ≤ jointForm A W X ∧ jointForm A W X ≤ 2*r := by
  dsimp only
  rw [joint_blocks,hn_sq_blkM]
  simp only [center_block,Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
      (auxiliary_bounds hS hw hz _).1,
    Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
      (auxiliary_bounds hS hw hz _).2⟩

end Kpz.Profile.Casimir
