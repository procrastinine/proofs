import Kpz.ThermalPressure.LazyPaired
import Kpz.ThermalPressure.LazyCellStep

/-!
# The Casimir of a transferred adjoint vector
-/

noncomputable section

open Matrix Finset Kpz.CurrentBound Kpz.LaxFamily Kpz.Lax
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.Gap Kpz.Profile.Casimir
open scoped Matrix.Norms.L2Operator

namespace Kpz.ThermalPressure.HalfLine

namespace OddCell

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
  {M B X Y Z : Matrix α α ℂ} {r D c ε : ℝ}

open Kpz.Yangian Kpz.Rows Kpz.Rows.Gate Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary
open Kpz.Yangian.Cells

variable {d m j : ℕ} [NeZero d] {R : Gate α d}

local notation "C" => Kpz.ThermalCurrent.Quadratic.singleton

variable {S : Tensor α d}

def laplace (S : Tensor α d) : Module.End ℂ (Matrix α α ℂ) :=
  ∑ i, ∑ j, adM (S i j) * adM (S j i)

omit [NeZero d] [Nonempty α] in
lemma laplace_apply (S : Tensor α d) (X : Matrix α α ℂ) :
    laplace S X = ∑ i, ∑ j, adM (S i j) (adM (S j i) X) := by
  simp only [laplace,LinearMap.sum_apply,mul_apply_eq_comp]

omit [NeZero d] [Nonempty α] in
lemma laplace_entry (hb : Brackets S S) (ht : trace S = 0) (k l : Fin d) :
    laplace S (S k l) = ((2*(d:ℝ):ℝ):ℂ) • S k l := by
  have h (i j k l : Fin d) : adM (S i j) (S k l) =
      (if i = l then S k j else 0) - (if k = j then S i l else 0) := hb i j k l
  have he (i j : Fin d) :
      adM (S i j) (adM (S j i) (S k l)) =
      (if j = l then S k j - (if k = j then S i i else 0) else 0) -
      (if k = i then (if i = l then S j j else 0) - S i l else 0) := by
    rw [h j i k l,map_sub]
    by_cases h₁ : j=l <;> by_cases h₂ : k=i <;> simp [h₁,h₂,h]
  rw [laplace_apply]
  simp only [he,sum_sub_distrib]
  rw [sum_comm (f:=fun i j => if k = i then (if i=l then S j j else 0) - S i l else 0)]
  have ht' : ∑ i, S i i = 0 := ht
  have hi : (∑ i, if k=l then S i i else 0) = 0 := by
    by_cases heq : k=l <;> simp [heq,ht']
  simp only [sum_ite_eq,sum_ite_eq',mem_univ,ite_true,sum_sub_distrib,sum_const,
    card_univ,Fintype.card_fin,hi,sub_zero,zero_sub,sub_neg_eq_add]
  rw [Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_natCast,mul_smul,
     two_smul,Nat.cast_smul_eq_nsmul]

omit [NeZero d] [Nonempty α] in
lemma spin_laplace (hb : Brackets S S) (ht : trace S = 0)
    (F : Module.End ℂ (Matrix α α ℂ))
    (hF : ∀ i X, F (adM (spins S i) X) = adM (spins S i) (F X))
    (hX : X ∈ Submodule.span ℂ (Set.range (spins S))) :
    laplace S (F X) = ((2*(d:ℝ):ℝ):ℂ) • F X := by
  have hG (i j : Fin d) (Y : Matrix α α ℂ) : adM (S i j) (F Y) = F (adM (S i j) Y) := by
    simpa only [spins_entry] using (hF (finProdFinEquiv (i,j)) Y).symm
  have he : laplace S X = ((2*(d:ℝ):ℝ):ℂ) • X :=
    eigenspace_span (fun i => laplace_entry hb ht (finProdFinEquiv.symm i).1
      (finProdFinEquiv.symm i).2) hX
  have hw : laplace S (F X) = F (laplace S X) := by
    simp only [laplace_apply,hG,map_sum]
  rw [hw,he,map_smul]

open scoped Kronecker

lemma laplace_energy (hs : Sᴴ = S)
    (he : laplace S X = ((2*(d:ℝ):ℝ):ℂ) • X) :
    hn (adM (flatten S) (auxHom α (Fin d) X))^2 = 2*d*hn X^2 := by
  have hc (i j : Fin d) :
      adM (S i j) X = (flatten.symm (adM (flatten S) (auxHom α (Fin d) X))) i j := by
    rw [adM_apply'' (flatten S), auxHom_apply]
    change _ = blkM (flatten S * (X ⊗ₖ 1)) i j - blkM ((X ⊗ₖ 1) * flatten S) i j
    rw [blkM_mul_kron,blkM_kron_mul]
    change _ = adM ((flatten.symm (flatten S)) i j) X
    rw [AlgEquiv.symm_apply_apply]
  have ha (i j : Fin d) : (S i j)ᴴ = S j i := by
    change Sᴴ j i = _
    rw [hs]
  have hd := congrArg (fun Y => pair X Y) he
  simp only [laplace_apply,pair_sum,ad_transfer X,ha,pair_smul,pair_self] at hd
  rw [sum_comm] at hd
  rw [← hd]
  let Y := adM (flatten S) (auxHom α (Fin d) X)
  simp only [hc]
  simpa only [Gap.mass,Y,AlgEquiv.apply_symm_apply] using flatten_energy (flatten.symm Y)


end OddCell

end Kpz.ThermalPressure.HalfLine
