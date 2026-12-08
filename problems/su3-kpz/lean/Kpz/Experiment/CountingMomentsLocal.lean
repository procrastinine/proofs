import Kpz.Experiment.CountingTwist
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! Volume-independent operator norms for the first two cut commutators. -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace Kpz.Experiment

open Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Kpz.Setting
open Kpz.Lax
variable {d : ℕ} [NeZero d]

/-- Ordinary matrix commutator with a finite charge. -/
def chargeCom {ι : Type*} [Fintype ι] (Q M : Matrix ι ι ℂ) := Q*M-M*Q

private lemma norm_chargeCom {ι : Type*} [Fintype ι] [DecidableEq ι] (Q M : Matrix ι ι ℂ) :
    ‖chargeCom Q M‖ ≤ 2*‖Q‖*‖M‖ := by
  apply (norm_sub_le ..).trans
  nlinarith only [norm_mul_le Q M,norm_mul_le M Q]

lemma norm_loc_op_le {L : ℕ} (j : Fin L) (q : Matrix (Fin d) (Fin d) ℂ) : ‖loc j q‖ ≤ ‖q‖ := by
  let f : Matrix (Fin d) (Fin d) ℂ →⋆ₐ[ℂ] Matrix (Cfg d L) (Cfg d L) ℂ :=
    { locAlg j with map_star' := fun x => (conjTranspose_loc j x).symm }
  exact NonUnitalStarAlgHom.norm_apply_le f q

private theorem cut_commutators {L i : ℕ} (hi : i+1<L) (q : Matrix (Fin d) (Fin d) ℂ) :
    let Q := prefixCharge q L (i+1)
    let G := loc (⟨i,by omega⟩ : Fin L) q
    let P := Psw (d:=d) (⟨i,by omega⟩ : Fin L) ⟨i+1,hi⟩
    chargeCom Q (HI d L) = chargeCom G P ∧ chargeCom Q (chargeCom Q (HI d L)) = chargeCom G (chargeCom G P) := by
  dsimp only
  let Q := prefixCharge q L (i+1)
  let B := prefixCharge q L i
  let G := loc (⟨i,by omega⟩ : Fin L) q
  let P := Psw (d:=d) (⟨i,by omega⟩ : Fin L) ⟨i+1,hi⟩
  have ec : chargeCom Q (HI d L) = chargeCom G P := by
    have h := prefix_continuity q i hi
    have ep : P*G = loc (⟨i+1,hi⟩ : Fin L) q*P := (loc'_mul_Psw (fin_ne_succ' hi) q).symm
    have he : (HI d L)*Q-Q*HI d L = P*G-G*P := by
      apply (smul_right_injective _ Complex.I_ne_zero)
      rw [ep]
      change Complex.I • (_*prefixCharge q L (i+1)-_ * _) = _
      rw [h,jcur,Matrix.sub_mul,←smul_neg]; congr 1; abel
    unfold chargeCom; linear_combination (norm := abel) -he
  change chargeCom Q (HI d L) = chargeCom G P ∧ chargeCom Q (chargeCom Q (HI d L))=chargeCom G (chargeCom G P)
  refine ⟨ec,?_⟩
  rw [ec]
  have e : Q=B+G := by simp [Q,B,G,prefixCharge,sum_range_succ,show i<L by omega]
  have hBG : Commute B G := prefix_commutes_loc (by omega) q
  have hBP : Commute B P := prefix_commutes_swap hi q
  have h : Commute B (chargeCom G P) := (hBG.mul_right hBP).sub_right (hBP.mul_right hBG)
  rw [e]; change (B+G)*chargeCom G P-chargeCom G P*(B+G) = _
  rw [Matrix.add_mul,Matrix.mul_add,h.eq]; unfold chargeCom; abel

/-- Uniform norms for the two commutators, with `‖q‖` the one-spin operator norm. -/
theorem cut_commutator_norms (q : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    ‖chargeCom (leftCharge q n) (HI d (2*n))‖ ≤ 2*‖q‖ ∧
    ‖chargeCom (leftCharge q n) (chargeCom (leftCharge q n) (HI d (2*n)))‖ ≤ 4*‖q‖^2 := by
  cases n with
  | zero => simp [leftCharge,prefixCharge,chargeCom]
  | succ i =>
    have hi : i+1<2*(i+1) := by omega
    obtain ⟨hc,hcc⟩ := cut_commutators hi q
    let G := loc (⟨i,by omega⟩ : Fin (2*(i+1))) q
    let P := Psw (d:=d) (⟨i,by omega⟩ : Fin (2*(i+1))) ⟨i+1,hi⟩
    have hg : ‖G‖ ≤ ‖q‖ := norm_loc_op_le _ _
    have hu : P ∈ unitary _ := by
      rw [Unitary.mem_iff,Matrix.star_eq_conjTranspose,Psw_conjTranspose (fin_ne_succ' hi),
        show P*P=1 from swap_mul_swap (siteMU_commutes (fin_ne_succ' hi))]
      exact ⟨rfl,rfl⟩
    have hP := CStarRing.norm_of_mem_unitary hu
    have hh : ‖chargeCom G P‖ ≤ 2*‖q‖ := by
      apply (norm_chargeCom ..).trans; rw [hP,mul_one]; linarith
    unfold leftCharge
    rw [hcc,hc]
    refine ⟨hh,?_⟩
    apply (norm_chargeCom G (chargeCom G P)).trans
    calc _ ≤ (2*‖q‖)*(2*‖q‖) := mul_le_mul (by linarith) hh (norm_nonneg _) (by positivity)
         _ = _ := by ring

end Kpz.Experiment

