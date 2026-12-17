import Kpz.ThermalCurrent.VertexLaurentSweepCross
import Kpz.ThermalCells.EncodeGate

/-!
# Exchanging two sweeps after grouping the physical sites

Embedding the physical algebra into a larger matrix algebra commutes
with every embedding of the auxiliary algebra. In particular, the
exchange of two rows retains its original matrix in cell coordinates.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.Yangian.Cells Kpz.Yangian.Mixed Kpz.Profile

namespace Kpz.ThermalCurrent.Laurent

variable {α γ ι κ : Type} [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {d m : ℕ}

lemma extend_interchange (f : Mat α →ₐ[ℂ] Mat γ) (g : Mat ι →ₐ[ℂ] Mat κ)
    (X : PairM α ι) :
    Cells.extend γ g (Cut.extend ι f X) = Cut.extend κ f (Cells.extend α g X) := by
  refine algHom_ext_kron ((Cells.extend γ g).comp (Cut.extend ι f))
    ((Cut.extend κ f).comp (Cells.extend α g)) ?_ ?_ X
  · intro A
    simp only [AlgHom.comp_apply,Cut.extend_auxHom,Cells.extend_aux]
  · intro A
    simp only [AlgHom.comp_apply,Cut.extend_siteHom,Cells.extend_site]

lemma Swaps.physical {M : PairM α γ} {U : PairM α ι} {W : PairM γ ι}
    (h : Swaps M U W) (g : Mat ι →ₐ[ℂ] Mat κ) :
    Swaps M (Cells.extend α g U) (Cells.extend γ g W) := by
  unfold Swaps
  have he := congrArg (Cells.extend (α × γ) g) h
  simpa only [map_mul,firstTwo,Cells.extend_aux,Mixed.left,Mixed.right,
    extend_interchange] using he

lemma Swaps.cell {M : PairM α γ} {R : Gate α d} {S : Gate γ d}
    (h : Swaps M R.R S.R) (m : ℕ) :
    Swaps M (cellGate R m).R (cellGate S m).R :=
  (h.sweep (lI m) (lI_nodup m)).physical (encode d m).toAlgHom

lemma swaps_of_legs {M : PairM α γ} {U : PairM α ι} {W : PairM γ ι}
    (h : emb12 M * emb13 U * emb23 W = emb23 W * emb13 U * emb12 M) :
    Swaps M U W := by
  apply (reindexAlgEquiv ℂ ℂ (Equiv.prodAssoc α γ ι)).injective
  simpa only [map_mul,as_first,as_left,as_right,← Matrix.mul_assoc] using h

end Kpz.ThermalCurrent.Laurent
