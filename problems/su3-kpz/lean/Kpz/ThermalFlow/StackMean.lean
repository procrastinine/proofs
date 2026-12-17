import Kpz.ThermalFlow.EmbeddedMean
import Kpz.ThermalTransport.StackTrain

/-!
# Bounds uniform in the number of registers

Each auxiliary spin acts on just one factor. For a product of sweeps
its commutator is bounded by the commutator of that factor alone. The
loss in the mean estimate is therefore linear in the number of sweeps.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.Rows.Finite
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalCurrent Kpz.Yangian.Cells
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

namespace Kpz.ThermalFlow

variable {α γ : Type} [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Turn Laurent

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : Set (Mat α)} {T : Set (Mat γ)} {P : Obs d n}
    {U : Joint α d n} {W : Joint γ d n} {M L E : ℝ}


def tests (S : Set (Mat α)) : (p : ℕ) → Set (Mat (Regs α p))
  | 0 => ∅
  | p+1 => join S (tests S p)

lemma ad_left (Z : Mat α) (U : Joint α d n) (γ : Type) [Fintype γ] [DecidableEq γ] :
    ‖adM (auxHom (α × γ) _ (auxHom α γ Z)) (eA2 γ U)‖ ≤ ‖adM (auxHom α _ Z) U‖ := by
  rw [ad_apply,← eA2_aux,← map_mul,← map_mul,← map_sub]
  exact norm_eA2 _ _

lemma ad_right (Z : Mat γ) (W : Joint γ d n) (α : Type) [Fintype α] [DecidableEq α] :
    ‖adM (auxHom (α × γ) _ (siteHom α γ Z)) (eB2 α W)‖ ≤ ‖adM (auxHom γ _ Z) W‖ := by
  rw [ad_apply,← eB2_aux,← map_mul,← map_mul,← map_sub]
  exact norm_eB2 _ _

lemma left_unitary (γ : Type) [Fintype γ] [DecidableEq γ] (h : Uᴴ * U = 1) :
    (eA2 γ U)ᴴ * eA2 γ U = 1 := by
  rw [← eA2_conjTranspose,← map_mul,h,map_one]

lemma right_unitary (α : Type) [Fintype α] [DecidableEq α] (h : Wᴴ * W = 1) :
    (eB2 α W)ᴴ * eB2 α W = 1 := by
  rw [← eB2_conjTranspose,← map_mul,h,map_one]

lemma unitary_ad [Nonempty α] (B : Mat α) {X : Mat α} (hx : Xᴴ * X = 1) :
    ‖adM B Xᴴ‖ ≤ ‖adM B X‖ := by
  have he : adM B Xᴴ = -(Xᴴ * adM B X * Xᴴ) := by
    rw [ad_apply,ad_apply,Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc Xᴴ X,hx,
      Matrix.one_mul,← Matrix.mul_assoc Xᴴ B X,Matrix.mul_assoc _ X Xᴴ,mul_eq_one_comm.mp hx,Matrix.mul_one,neg_sub]
  rw [he,norm_neg]
  refine (norm_mul_le ..).trans ?_
  rw [l2_opNorm_conjTranspose,norm_unitary hx,mul_one]
  exact (norm_mul_le ..).trans_eq (by rw [l2_opNorm_conjTranspose,norm_unitary hx,one_mul])

variable [NeZero d] [Nonempty α] [Nonempty γ]

lemma Slow.combine (h : Slow S E U) (g : Slow T E W)
    (hu : Uᴴ * U = 1) (hw : Wᴴ * W = 1) :
    Slow (join S T) E (eB2 α W * eA2 γ U) := by
  rintro _ (⟨Z,hZ,rfl⟩|⟨Z,hZ,rfl⟩)
  · rw [ad_mul,ad_eq_zero (commute_eB2 W Z).symm.eq,Matrix.zero_mul,zero_add]
    refine (norm_mul_le ..).trans ?_
    rw [norm_unitary (right_unitary α hw),one_mul]
    exact (ad_left ..).trans (h Z hZ)
  rw [ad_mul,ad_eq_zero (commute_eA2 U Z).symm.eq,Matrix.mul_zero,add_zero]
  refine (norm_mul_le ..).trans ?_
  rw [norm_unitary (left_unitary γ hu),mul_one]
  exact (ad_right ..).trans (g Z hZ)

variable {R : Gate α d}

lemma Slow.stack (h : Slow S E (R.Ug (r:=n))) (p : ℕ) :
    Slow (tests S p) E ((R.pow p).Ug (r:=n)) := by
  induction p with
  | zero => exact fun _ he => (Set.notMem_empty _ he).elim
  | succ p ih =>
    change Slow (join S (tests S p)) E ((R.stack (R.pow p)).Ug (r:=n))
    rw [Gate.stack_Ug]
    exact h.combine ih R.Ug_unitary.1 (R.pow p).Ug_unitary.1

omit [Nonempty α] in
theorem Mean.stack (h : Mean P S R.Ug M L) (hm : 0 ≤ M) (p : ℕ) :
    Mean P (tests S p) (R.pow p).Ug (p*M) (p*L) := by
  induction p with
  | zero =>
    change Mean P ∅ (Gate.unitGate d).Ug ((0:ℕ)*M) ((0:ℕ)*L)
    intro γ _ _ _ f E hE X _
    simp [Gate.unitGate_Ug]
  | succ p ih =>
    change Mean P (join S (tests S p)) (R.stack (R.pow p)).Ug _ _
    have h' : ((p+1:ℕ):ℝ) * M = M+p*M := by push_cast; ring
    have h'' : ((p+1:ℕ):ℝ) * L = L+p*L := by push_cast; ring
    rw [h',h'',Gate.stack_Ug]
    intro γ _ _ _ f
    exact h.combine ih (R.pow p).Ug_unitary.1 hm f

omit [NeZero d] in
lemma Mean.expectation (h : Mean P S U M L) (hE : 0 ≤ E)
    {Y : Joint α d n} (hy : Slow S E Y) :
    ‖contract P (Uᴴ * Y * U) - contract P Y‖ ≤ M * ‖Y‖ + L * E := by
  let f : Emb α α := StarAlgHom.id _ _
  have ht : f '' S = S := Set.image_id S
  have hu : extendStar _ f U = U := by
    apply blkM_ext
    intro i j
    rw [extendStar_entry]
    rfl
  have hh := h f hE Y (by rw [ht]; exact hy)
  rw [hu] at hh
  exact hh

end Kpz.ThermalFlow
