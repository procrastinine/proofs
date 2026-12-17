import Kpz.ThermalFlow.GateMean
import Kpz.ThermalRegister.CellBlocks

/-!
# Arbitrary grouping of the first-commutator estimate

Pulling the expectation back along a trace-preserving embedding on
the physical spins leaves the constants unchanged. In particular the
mean estimate uses the actual microscopic length of the interval.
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

open Sparse Kpz.ThermalTransport.Difference

variable {j m l : ℕ}

lemma physical_norm (f : Emb ι γ) (X : PairM α ι) :
    ‖Cells.extend α f.toAlgHom X‖ ≤ ‖X‖ := by
  let F : Emb (α × ι) (α × γ) :=
    { Cells.extend α f.toAlgHom with
      map_star' := Cells.extend_star f.toAlgHom (fun _ => star_adj f _) }
  exact NonUnitalStarAlgHom.norm_apply_le F X

lemma commute_physical {κ : Type} [Fintype κ] [DecidableEq κ]
    (f : Emb α γ) (g : Mat ι →ₐ[ℂ] Mat κ) (X : PairM α ι) :
    Cells.extend γ g (extendStar _ f X) = extendStar _ f (Cells.extend α g X) := by
  rw [kron_decomp X]
  simp only [map_sum,map_smul,map_mul,extendStar_aux,extendStar_site,Cells.extend_aux,Cells.extend_site]

lemma Mean.pull {e : ℕ} (f : Emb (Cfg d n) (Cfg e j)) (ht : ∀ Y, ntr (f Y) = ntr Y)
    (h : Mean (f P) S (Cells.extend α f.toAlgHom U) M L) (hM : 0 ≤ M) :
    Mean P S U M L := by
  intro γ _ _ _ g E hE X hx
  let F := Cells.extend γ f.toAlgHom
  have hX : Slow (g '' S) E (F X) := by
    intro Z hZ
    have he : adM (auxHom γ _ Z) (F X) = F (adM (auxHom γ _ Z) X) := by
      rw [ad_apply,ad_apply,map_sub,map_mul,map_mul]
      simp only [F,Cells.extend_aux]
    rw [he]
    exact (physical_norm f _).trans (hx Z hZ)
  have hn := (h g hE _ hX).trans
    (add_le_add (mul_le_mul_of_nonneg_left (physical_norm f X) hM) le_rfl)
  have he (Y) : contract P Y = contract (f P) (F Y) :=
    (extend_contract f.toAlgHom (fun _ => ht _) _ _).symm
  rw [he X,he,map_mul F,map_mul F]
  simp only [F,Cells.extend_star f.toAlgHom (fun _ => star_adj f _),commute_physical]
  exact hn

lemma Mean.group (R : Gate α d) {P : Obs (d^m) l}
    (h : Mean ((cellMap d m l).symm P) S R.Ug M L) (hM : 0 ≤ M) :
    Mean P S (cellGate R m).Ug M L := by
  let f : Emb (Cfg (d^m) l) (Cfg d (m*l)) :=
    { (cellMap d m l).symm.toAlgHom with map_star' := cellMap_inv_star }
  intro γ _ _ _ g
  refine Mean.pull (U:=(cellGate R m).Ug (r:=l)) (P:=P) (j:=m*l) (e:=d)
    (S:=S) (L:=L) f cellMap_inv_trace ?_ hM g
  have he (Z : Joint α d (m*l)) :
      Cells.extend α f.toAlgHom (Cells.extend α (cellMap d m l).toAlgHom Z) = Z := by
    rw [kron_decomp Z]
    simp only [map_sum,map_smul,map_mul,Cells.extend_aux,Cells.extend_site,f,AlgEquiv.toAlgHom_apply,
      AlgEquiv.symm_apply_apply]
  rw [ug_cellGate,he]
  intro γ _ _ _ k
  exact h k

theorem graded_cell_mean [NeZero d] {J : Type*} [Fintype J] {Q : PairSpectrum A V J}
    {g : J → ℕ} {R : Gate α d} {σ B : ℝ} (h : GradeClusters Q g R σ B j)
    (hv : V.cT ≠ 0) (hσ : 0 < σ) (hB : 0 ≤ B)
    {P : Obs (d^m) l} (hp : 0 ≤ P) (hn : ntr P = 1)
    (hi : ∀ i, Commute P (sumSpin (cellSpin (V.T i) m) l)) :
    Mean P (Set.range A.T) (cellGate R m).Ug
      (meanLoss V (m*l) (Real.pi * B / σ) (pairFlowCost V B / σ))
      (Turn.cost V * (↑(m*l:ℕ):ℝ) * (Real.pi / σ)) := by
  have hinv : SpinInvariant V ((cellMap d m l).symm P) := by
    intro a
    rw [commute_iff_eq]
    apply (cellMap d m l).injective
    rw [map_mul,map_mul,AlgEquiv.apply_symm_apply,cellMap_spin]
    exact (hi a).eq
  intro γ _ _ _ f
  exact Mean.group (m:=m) (P:=P) (l:=l) R (graded_mean h hv hσ hB (cellMap_inv_positive hp)
    ((cellMap_inv_trace P).trans hn) hinv)
    (meanLoss_nonneg _ _ (by positivity) (div_nonneg (pairFlowCost_nonneg V hB) hσ.le)) f

end Kpz.ThermalFlow
