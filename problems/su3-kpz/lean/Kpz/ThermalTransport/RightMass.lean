import Kpz.ThermalTransport.RightExtension
import Kpz.Profile.WaveGate

/-!
# Removing a rightward register without a symmetry of the Hamiltonian

The rightward sweep uses a fresh suffix. Its gap estimate uses
pinching on that suffix. For a tracial run the inverse gate
identifies rightward conjugation with a tracial absorption problem
on the list of fresh sites in increasing order.
-/

noncomputable section
open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound
  Kpz.ThermalState Kpz.ThermalState.Block Kpz.Yangian
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport.Auxiliary

variable {α : Type} [Fintype α] [DecidableEq α] {d m k : ℕ} [NeZero d]
    (R : Gate α d) (P : Obs d m) (Q : Obs d k) (M : Joint α d m)

omit [DecidableEq α] in
theorem square_pad_left (hq : ntr Q = 1) :
    square (pad (m+k) 0 M) (tensor P Q) = square M P := by
  have hm : 0+m ≤ m+k := by omega
  rw [square,square,average_apply,average_apply,← pad_star,← pad_mul _ _ hm,
    ptrA_pad,ntr_mul_comm,tensor,← Matrix.mul_assoc,← padL_mul hm,
    ntr_separate (prefix_before _) (pad_after _),ntr_pad hm,ntr_pad le_rfl,hq,mul_one,ntr_mul_comm]

variable [Nonempty α]

def rightMass (A : Matrix α α ℂ) (n : ℕ) : Obs d n →ₗ[ℝ] ℝ :=
  square (residual (rightRegister R A n))

theorem rightMass_bounds (A : Matrix α α ℂ) (hp : 0 ≤ P) (hp' : ntr P = 1) :
    0 ≤ rightMass R A m P ∧ rightMass R A m P ≤ ‖A‖^2 + 1 := by
  let f : Matrix α α ℂ →⋆ₐ[ℂ] Joint α d m :=
    { auxHom α (Cfg d m) with map_star' := fun X => (conjTranspose_auxHom X).symm }
  have he := sweep_norm (U := (R.Ug (r := m))ᴴ)
    (by rw [Matrix.conjTranspose_conjTranspose,R.Ug_unitary.2]) (f A)
  rw [Matrix.conjTranspose_conjTranspose] at he
  have hn : ‖rightRegister R A m‖ ≤ ‖A‖ := he.trans (NonUnitalStarAlgHom.norm_apply_le f A)
  refine ⟨square_nonneg _ P hp,(square_residual _ P hp).trans ?_⟩
  exact (square_le _ P hp hp').trans
    ((pow_le_pow_left₀ (norm_nonneg _) hn 2).trans (le_add_of_nonneg_right zero_le_one))

theorem square_right_gap (hq : ntr Q = 1) (ht : 0 ≤ tensor P Q) :
    square (extendRight R (m+k) k M) (tensor P Q) ≤
      (Fintype.card α:ℝ)^2 * square M P := by
  let X := pad (m+k) 0 M
  let U := (R.Pk (r := m+k) m k)ᴴ
  have hu : U * Uᴴ = 1 := by
    unfold U
    rw [Matrix.conjTranspose_conjTranspose,(suffix_unitary R le_rfl).2]
  have hu' : Uᴴ * U = 1 := by
    unfold U
    rw [Matrix.conjTranspose_conjTranspose,(suffix_unitary R le_rfl).1]
  have he' (V : Joint α d (m+k)) (hV : V * Vᴴ = 1) :
      (Vᴴ * X * V)ᴴ * (Vᴴ * X * V) = Vᴴ * (Xᴴ*X) * V := by
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V Vᴴ,hV,Matrix.one_mul]
  have he := he' U hu
  have hc : Commute (siteHom α _ (ptrA (Xᴴ*X))) U := by
    unfold X U
    rw [← pad_star,← pad_mul _ _ (by omega : 0+m ≤ m+k),ptrA_pad]
    exact (commute_suffix R (prefix_before _) k).2
  have hi := sandwich_mono (pinching (show 0 ≤ Xᴴ * X from star_mul_self_nonneg _)) U
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc _ (siteHom _ _ _),hc.eq,
    ← Matrix.mul_assoc _ U,hu',Matrix.one_mul] at hi
  have hE : extendRight R (m+k) k M = Uᴴ * X * U := by
    unfold U X
    rw [Matrix.conjTranspose_conjTranspose,extendRight_eq]
  rw [hE,square,he,← square_pad_left P Q M hq]
  refine (average_mono _ _ _ ht hi).trans_eq ?_
  rw [average_smul,average_apply,Gate.ptrA_siteHomG]
  rfl

theorem rightMass_gap (A : Matrix α α ℂ) (hp : 0 ≤ P) (hq : 0 ≤ Q) (hq' : ntr Q = 1) :
    rightMass R A (m+k) (tensor P Q) ≤ (Fintype.card α:ℝ)^2 * rightMass R A m P := by
  rw [rightMass,rightRegister_residual]
  exact (square_residual _ _ (tensor_nonnegative hp hq)).trans
    (square_right_gap R P Q _ hq' (tensor_nonnegative hp hq))

theorem prefix_avoid {j : Fin (m+k)} (hj : m ≤ j.val) :
    (SU α j).Comm (pad (m+k) 0 M) := by
  rw [decompose M]
  simp only [map_sum,pad_mul _ _ (by omega : 0+m ≤ m+k),pad_site,pad_aux]
  refine (SU α j).comm_sum _ fun a _ => (SU α j).comm_sum _ fun b _ =>
    (SU α j).comm_mul (comm_siteHom_of (prefix_before _ j hj)) ?_
  intro i l
  exact aux_site_comm _ _

variable {C c L : ℝ}

/-- Absorption on a tracial suffix in increasing site order. -/
def SuffixDecay (C c L : ℝ) : Prop :=
  ∀ (m k : ℕ) (Y : Joint α d (m+k)),
    (∀ j ∈ lr (m+k) m k, (SU α j).Comm Y) →
      hn (residual (R.Pk m k * Y * (R.Pk m k)ᴴ)) ≤
        C * Real.exp (-(c*k/L)) * hn Y

theorem suffix_of_skew (ha : R.Absorbs C c L) (hR : R.Rᴴ = -R.R) :
    SuffixDecay R C c L := by
  intro m k Y hy
  have h := ha (m+k) (lr _ m k) (lr_nodup _) Y hy
  rw [← R.Pk_conj hR,lr_length k le_rfl] at h
  exact h

omit [Nonempty α] [NeZero d] in
theorem suffix_of_inverse (ha : (Profile.inverseGate R).Absorbs C c L) :
    SuffixDecay R C c L := by
  intro m k Y hy
  have h := ha (m+k) (lr _ m k) (lr_nodup _) Y hy
  rw [Profile.inverseGate_list,Matrix.conjTranspose_conjTranspose,lr_length k le_rfl] at h
  exact h

theorem square_right_run (ha : SuffixDecay R C c L) (k : ℕ) (hp : 0 ≤ P) :
    square (residual (extendRight R (m+k) k M)) (tensor P (1:Obs d k)) ≤
      (C * Real.exp (-(c*k/L)))^2 * square M P := by
  let B := CFC.sqrt P
  have hB : B * Bᴴ = P := by
    rw [show Bᴴ = B from IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg P)]
    exact CFC.sqrt_mul_sqrt_self P
  let D := padL d 0 (m+k) 0 m B
  have hm : 0+m ≤ m+k := by omega
  have hD : D * Dᴴ = tensor P (1:Obs d k) := by
    unfold D
    rw [tensor,padL_one,Matrix.mul_one,← Experiment.pad_adjoint,← padL_mul hm,hB]
  let Y := pad (m+k) 0 M * siteHom α _ D
  have hY : Y = pad (m+k) 0 (M * siteHom α _ B) := by
    rw [pad_mul _ _ hm,pad_site]
  have hcomm : ∀ j ∈ lr (m+k) m k, (SU α j).Comm Y := by
    intro j hj
    rw [hY]
    exact prefix_avoid _ (lr_mem _ j hj).1
  have he : residual (extendRight R (m+k) k M) * siteHom α _ D =
      residual (R.Pk m k * Y * (R.Pk m k)ᴴ) := by
    rw [← residual_right,extendRight_eq]
    have hx := (commute_suffix R (m := m) (n := m+k) (X := D) (prefix_before B) k).2
    simp only [Y,Matrix.mul_assoc,hx.eq]
  have h := ha m k Y hcomm
  rw [← square_pad_left P (1:Obs d k) M ntr_one,square_weighted _ _ hD,
    square_weighted _ _ hD,he,mul_left_comm ((C * _)^2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← mul_pow,residual_eq]
  exact pow_le_pow_left₀ (hn_nonneg _) h 2

theorem rightMass_run (ha : SuffixDecay R C c L) (k : ℕ)
    (A : Matrix α α ℂ) (hp : 0 ≤ P) :
    rightMass R A (m+k) (tensor P (1:Obs d k)) ≤
      (C * Real.exp (-(c*k/L)))^2 * rightMass R A m P := by
  rw [rightMass,rightRegister_residual]
  exact square_right_run R P _ ha k hp

end Kpz.ThermalTransport.Auxiliary
