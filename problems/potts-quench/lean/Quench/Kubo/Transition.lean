module

public import Quench.Kubo.Ring

/-!
# A nonzero transition for every nonconstant spin field

A single recolouring at the detector changes the diagonal source and
has a nonzero off-diagonal Hamiltonian element. The source therefore
cannot preserve each eigenspace of the Hamiltonian, independently of
the momentum and system size.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Kubo

open Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {n : ℕ} {p β t τ : ℝ} {f : C → ℝ}

local notation "X" => (Fin n → C)

variable [NeZero n] {S : RowSpectrum C n}

omit [DecidableEq C] in
theorem nonconstant (hf : ∑ i, f i = 0) (hn : f ≠ 0) : ∃ a b, f a ≠ f b := by
  by_contra! hc
  apply hn
  funext a
  have h : ∑ i, f i = ∑ _ : C, f a := sum_congr rfl fun _ _ => hc _ _
  rw [hf,sum_const,card_univ,nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (by positivity)

omit [Nonempty C] in
theorem source_changes (hf : ∃ a b, f a ≠ f b) (p : ℝ) :
    ¬ Commute (H (finRotate n)) (source p f n) := by
  obtain ⟨c,d,hcd⟩ := hf
  let a : X := fun _ => c
  let b : X := fun i => if i = 0 then d else c
  have hb (i : Fin n) (hi : i ≠ 0) : b i = a i := ite_eq_right hi
  have hne : a ≠ b := by
    intro he
    apply hcd
    simpa [a,b] using congrArg f (congrFun he 0)
  have he : field p f a ≠ field p f b := by
    unfold field
    rw [← add_sum_erase _ _ (mem_univ 0),← add_sum_erase _ (fun k : Fin n =>
      Real.cos (p*k.val) * f (b k)) (mem_univ 0)]
    have hs : ∑ k ∈ univ.erase (0 : Fin n), Real.cos (p*k.val) * f (b k) =
        ∑ k ∈ univ.erase (0 : Fin n), Real.cos (p*k.val) * f (a k) :=
      sum_congr rfl fun k hk => by rw [hb k (mem_erase.mp hk).1]
    intro heq
    rw [hs] at heq
    exact hcd (by simpa [a,b] using add_right_cancel heq)
  have hn : H (finRotate n) a b ≠ 0 := by
    have hp : 0 < ∑ i, recolour i a b := by
      refine sum_pos' (fun i _ => prod_nonneg fun j _ => ?_) ⟨0,mem_univ _,?_⟩
      · unfold δ
        split <;> norm_num
      · rw [recolour,prod_eq_one]
        · exact one_pos
        intro j hj
        rw [hb j (mem_erase.mp hj).1]
        simp
    simpa only [H,show δ a b=0 by simp [δ,hne],mul_zero,zero_sub,sum_neg_distrib,
      neg_ne_zero] using hp.ne'
  intro h
  rw [source_diag] at h
  have hu := congrArg (fun M => M a b) h.eq
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,mul_comm (field p f a)] at hu
  exact he (mul_left_cancel₀ hn hu.symm)

omit [Nonempty C] in
theorem transition (h : S.Orthonormal) (hf : ∃ a b, f a ≠ f b) (p : ℝ) :
    ∃ i j, shift S i j ≠ 0 ∧ S.entry (field p f) i j ≠ 0 := by
  by_contra! hh
  apply source_changes (n := n) hf p
  rw [source_diag]
  let A := (H (C := C) (finRotate n)).map Complex.ofReal
  let D := (Matrix.diagonal (field p f) : Matrix X X ℝ).map Complex.ofReal
  have h₁ (i : X) : A *ᵥ (S.line i).v = (↑(S.line i).energy : ℂ) • (S.line i).v :=
    (S.line i).H_action
  have h₂ (j : X) : A *ᵥ (D *ᵥ (S.line j).v) = D *ᵥ (A *ᵥ (S.line j).v) := by
    rw [h₁ j,mulVec_smul,← h.resolve (D *ᵥ (S.line j).v), Matrix.mulVec_sum,Finset.smul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_smul,h₁]
    by_cases he : shift S i j = 0
    · rw [sub_eq_zero.mp he,smul_comm]
    change S.entry (field p f) i j • _ = _ • S.entry (field p f) i j • _
    rw [hh i j he,zero_smul,zero_smul,smul_zero]
  have h₃ : A * D = D * A := by
    apply Matrix.mulVec_injective
    funext y
    rw [← h.resolve y,Matrix.mulVec_sum,Matrix.mulVec_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mulVec_smul,mulVec_smul,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,h₂]
  change (H (finRotate n)).map Complex.ofRealHom * (Matrix.diagonal (field p f)).map Complex.ofRealHom =
    (Matrix.diagonal (field p f)).map Complex.ofRealHom * (H (finRotate n)).map Complex.ofRealHom at h₃
  rw [← Matrix.map_mul,← Matrix.map_mul] at h₃
  ext i j
  exact Complex.ofReal_injective (congrArg (fun M => M i j) h₃)

end Quench.Potts.Kubo
end
