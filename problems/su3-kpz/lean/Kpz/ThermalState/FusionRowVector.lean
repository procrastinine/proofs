import Kpz.ThermalState.FusionRowWord

/-!
# A highest vector from the rows and columns of a rectangle
-/

noncomputable section

open Kpz.Lax Matrix Equiv Finset Kpz.Profile.Scatter
open scoped BigOperators ComplexOrder

namespace Kpz.ThermalState.Fusion

variable {d b m : ℕ} {ψ : Cfg d (b*m) → ℂ}

lemma id_block {c n : ℕ} (y : Cfg c n) : (1 : Perm (Fin n)) ∈ blockPerms y :=
  mem_blockPerms.mpr fun _ => rfl

lemma column_evaluation (hb : b ≤ d) :
    columnWord (m:=m) hb (row hb) = 1 := by
  rw [columnWord,block_apply,Finset.sum_apply,Finset.sum_eq_single 1]
  · simp [parityWeight,relabel_apply,wordVector]
  · intro σ hσ hn
    have he : row hb ∘ ⇑σ ≠ row (m:=m) hb := by
      intro h
      apply hn
      ext p : 1
      have hr : (σ p).divNat = p.divNat :=
        Fin.ext (congrArg (fun x : Fin d => x.val) (congrFun h p))
      have hc : (σ p).modNat = p.modNat := mem_blockPerms.mp hσ p
      apply (finProdFinEquiv : Fin b × Fin m ≃ Fin (b*m)).symm.injective
      exact Prod.ext hr hc
    rw [Pi.smul_apply,relabel_apply,wordVector,ite_eq_right he,smul_zero]
  · exact fun hn => (hn (id_block _)).elim

def inRows (ψ : Cfg d (b*m) → ℂ) :=
  blockSum false (fun p => p.divNat) ψ

lemma symmetric_inRows (ψ : Cfg d (b*m) → ℂ) : RowSymmetric (inRows ψ) := by
  intro p q he
  change relabel (swap p q) (inRows ψ) = inRows ψ
  rw [inRows,block_left (y:=fun i => i.divNat) (p:=p) (q:=q) he]
  simp [parityWeight]

def rowVector (hb : b ≤ d) : Cfg d (b*m) → ℂ := inRows (columnWord hb)

lemma rowVector_ne (hb : b ≤ d) : rowVector (m:=m) hb ≠ 0 := by
  intro hz
  have he := congrFun hz (row hb)
  rw [rowVector,inRows,block_apply,Finset.sum_apply,Pi.zero_apply] at he
  let y : Cfg b (b*m) := fun p => p.divNat
  have h (σ : Perm (Fin (b*m))) (hσ : σ ∈ blockPerms y) :
      (parityWeight false σ • relabel σ (columnWord hb)) (row hb) = 1 := by
    have hfix : row hb ∘ ⇑σ = row hb :=
      funext fun i => congrArg (Fin.castLE hb) (mem_blockPerms.mp hσ i)
    rw [Pi.smul_apply,relabel_apply,hfix,column_evaluation]
    simp [parityWeight]
  rw [sum_congr rfl h,Finset.sum_const,nsmul_eq_mul,mul_one] at he
  exact Nat.cast_ne_zero.mpr (card_pos.mpr (show (blockPerms y).Nonempty from
    ⟨1,id_block y⟩)).ne' he

lemma rowVector_highest (hb : b ≤ d) :
    Extremal (slotSpin d (b*m)) (rowVector hb) (fun i => (level b m i:ℂ)) where
  diag i := by
    change Gfull d (b*m) i i *ᵥ _ = _
    rw [rowVector,inRows,columnWord,block_unit,block_unit,diagonal_word,row_card,
      map_smul,map_smul]
    unfold level
    split <;> simp
  kill i j hj := by
    change Gfull d (b*m) j i *ᵥ _ = _
    rw [rowVector,inRows,block_unit,column_kill hb j i hj,map_zero]

end Kpz.ThermalState.Fusion
