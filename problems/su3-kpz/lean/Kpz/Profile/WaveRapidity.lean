import Kpz.LaxFamily.SectorChain

/-!
# Change of rapidity in the sector chain

The linear term in the conjugation of an auxiliary observable is a
commutator with the represented Lie algebra. It does not move the
observable between sectors. The entire off-diagonal part of the transition
matrix therefore changes by a common factor, also for the inverse gate.
-/
noncomputable section
open Real Matrix
open scoped Kronecker
namespace Kpz.Profile

open Kpz.Rows Kpz.CurrentBound Kpz.LaxFamily
variable {N d : ℕ} {S : Kpz.LaxFamily.Setting N d}
variable {ι : ℕ → Type} [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)]
variable {F : LaxData S ι} {s : ℕ}

/-- The amplitude ratio W/(W+u²), where W is the squared eigenvalue at
zero rapidity. Transition probabilities use its square. -/
def rapidityRatio (W u : ℝ) := W/(u^2+W)

lemma rapidityRatio_pos {W : ℝ} (h : 0 < W) (u : ℝ) : 0 < rapidityRatio W u := by
  unfold rapidityRatio
  positivity

lemma rapidityRatio_le_one {W : ℝ} (h : 0 < W) (u : ℝ) : rapidityRatio W u ≤ 1 :=
  (div_le_one (by positivity : 0 < u^2+W)).mpr (by nlinarith)

section Projection
variable {α : Type} [Fintype α] [DecidableEq α]
variable {A : Rep S.𝔤 α} {κ c W : ℝ}

/-- The projection need only commute with the auxiliary Lie action.
In particular it may project onto an entire eigenspace of the Casimir. -/
theorem off_diagonal_amplitude (hW : 0 < W)
    (hz : Zof A κ c * Zof A κ c = (W:ℂ) • 1) (u : ℝ)
    (P : Module.End ℂ (Matrix α α ℂ))
    (hP : ∀ b Y, P (adM (A.T b) Y) = adM (A.T b) (P Y))
    {Y : Matrix α α ℂ} (hY : P Y = 0) :
    liftL P ((Rof A κ c W u)ᴴ * (Y ⊗ₖ 1) * Rof A κ c W u) =
      (rapidityRatio W u : ℂ) •
        liftL P ((Rof A κ c W 0)ᴴ * (Y ⊗ₖ 1) * Rof A κ c W 0) := by
  let Z := Zof A κ c
  let B := Y ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)
  have hu (t : ℝ) : (Rof A κ c W t)ᴴ * B * Rof A κ c W t =
      (((t^2+W)⁻¹:ℝ):ℂ) •
      (((t:ℂ)^2+W) • B + (Complex.I*t) • (B*Z-Z*B)
        - (1/2:ℂ) • (Z*(Z*B-B*Z)-(Z*B-B*Z)*Z)) := by
    rw [conj_Rof _ _ _ _ _ (by positivity),sandwich _ _ _ _ hz]
  have hc : liftLin P (B*Z-Z*B) = 0 := by
    rw [← neg_sub,Zof_comm,map_neg,map_smul,comm_Xof_kron_one',map_sum]
    simp only [liftLin_apply,liftL_kron,hP,hY,map_zero,zero_kronecker,Finset.sum_const_zero,
      smul_zero,neg_zero]
  have hB : liftLin P B = 0 := by
    unfold B
    rw [liftLin_apply,liftL_kron,hY,zero_kronecker]
  rw [← liftLin_apply,← liftLin_apply,hu u,hu 0]
  simp only [map_smul,map_add,map_sub,hc,hB,smul_zero,zero_add,zero_sub,ne_eq,
    OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
  rw [smul_smul]
  congr 1
  unfold rapidityRatio
  rw [← Complex.ofReal_mul]
  congr 1
  field_simp

lemma gate_inverse_formula (A : Rep S.𝔤 α) (κ c W u : ℝ) :
    (Rof A κ c W u)ᴴ = -Rof A κ c W (-u) := by
  rw [Rof_conjTranspose]
  unfold Rof
  simp only [neg_sq,Complex.ofReal_neg,neg_smul,← smul_neg]
  module

end Projection

/-- All off-diagonal probabilities acquire the same factor. -/
theorem real_rapidity_transition (hF : F.R1) (hs : 1 ≤ s) (u : ℝ)
    (P : LaxData.Sectors (F.aux s).T) {j l : Fin (P.k+1)} (hjl : j ≠ l) :
    LaxData.pjl (F.R s u) (P.P j) (P.P l) = rapidityRatio (F.W s) u ^ 2 *
      LaxData.pjl (F.R s 0) (P.P j) (P.P l) := by
  unfold LaxData.pjl
  rw [mul_left_comm (rapidityRatio _ _ ^ 2)]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [laxR_eq,laxR_eq,off_diagonal_amplitude (hF s hs).1 (hF s hs).2 u (P.P l)
      (P.P_adM l) (P.P_orth hjl.symm _),
    ← hn_sq,← hn_sq,hn_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

lemma real_gate_inverse (F : LaxData S ι) (s : ℕ) (u : ℝ) :
    (F.R s u)ᴴ = -F.R s (-u) := by
  rw [laxR_eq,laxR_eq,gate_inverse_formula]

theorem inverse_rapidity_transition (hF : F.R1) (hs : 1 ≤ s) (u : ℝ)
    (P : LaxData.Sectors (F.aux s).T) {j l : Fin (P.k+1)} (hjl : j ≠ l) :
    LaxData.pjl (F.R s u)ᴴ (P.P j) (P.P l) = rapidityRatio (F.W s) u ^ 2 *
      LaxData.pjl (F.R s 0) (P.P j) (P.P l) := by
  rw [real_gate_inverse]
  have he : LaxData.pjl (-F.R s (-u)) (P.P j) (P.P l) =
      LaxData.pjl (F.R s (-u)) (P.P j) (P.P l) := by
    simp only [LaxData.pjl,conjTranspose_neg,Matrix.neg_mul,Matrix.mul_neg,neg_neg]
  rw [he,real_rapidity_transition hF hs (-u) P hjl,rapidityRatio,rapidityRatio,neg_sq]

end Kpz.Profile
