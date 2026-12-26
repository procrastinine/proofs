import Kpz.Ballistic.Large
import Kpz.ThermalCorrected.ProductMean
import Kpz.ThermalOrder.EndMean
import Kpz.ThermalOrder.FieldVariation

/-!
# The two independent factors at a free end

At zero coupling the register has its own Gibbs weight. Its field
still varies in a response experiment. The second factor is the end
expectation in the chain with no register.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d m n : ℕ} [NeZero d]
open Kpz.ThermalDefect Kpz.Yangian
variable {η : Bond d} {β : ℝ} {ψ q : One d} {X E : Term α d} {b : Bool}
variable {R : Gate α d} {Q P : Matrix α α ℂ}
open Kpz.ThermalCorrected
open Kpz.ThermalOrder.Boundary (vary vary_admissible)

omit [Nonempty α] [NeZero d] in
lemma site_pair (A : Matrix α α ℂ) (B : One d) (i : Fin n) :
    thA i (A ⊗ₖ B) = A ⊗ₖ loc i B := by
  have h : A ⊗ₖ B = auxHom α _ A * siteHom α _ B := by
    rw [auxHom_apply,siteHom_apply,← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
  rw [h,map_mul,thA_aux,thA_site,auxHom_apply,siteHom_apply,← mul_kronecker_mul,
    Matrix.mul_one,Matrix.one_mul]

omit [Nonempty α] [NeZero d] in
lemma product_pair (H B : Obs d n) (A : Matrix α α ℂ) :
    productMean H 1 (A ⊗ₖ B) = gibbs H 1 B • A := by
  ext i j
  rw [productMean_apply,Matrix.smul_apply,smul_eq_mul,mul_comm,← gibbs_smul]
  rfl

lemma free_pair (hP : Pᴴ = P) (hψ : Admissible η ψ)
    (A : Matrix α α ℂ) (B : One d) (β : ℝ) (n : ℕ) :
    gibbs (endWeight η β ψ ((β:ℂ) • 0 - auxHom α _ P) false n) 1
      (thA 0 (A ⊗ₖ B)) =
        gibbs (-P) 1 A * gibbs (fieldEnergy η β ψ n) 1 (loc 0 B) := by
  have hn : (-P)ᴴ = -P := by rw [conjTranspose_neg,hP]
  rw [endWeight,smul_zero,zero_sub,map_neg,thA_aux,← map_neg,add_comm (siteHom _ _ _),site_pair,
    gibbs_product _ _ _ hn (hψ.exponent _ _),product_pair,gibbs_smul,mul_comm]

lemma physical_limit (hψ : Admissible η ψ) (β : ℝ) (B : One d) :
    Tendsto (fun n : ℕ => gibbs (fieldEnergy η β ψ n) 1 (loc 0 B)) atTop
      (𝓝 (Kpz.ThermalOrder.endMean η β ψ B)) := by
  let O : Matrix Unit Unit ℂ := 0
  have ho : Oᴴ = O := conjTranspose_zero
  have hh := detached_conserved ho ho (.refl O) (Commute.zero_right _)
    hψ (Admissible.zero η) β
  have ht := hh.mean_limit (1 ⊗ₖ B) 0 (by norm_num)
  have hm : Tendsto (fun n : ℕ => gibbs (fieldEnergy η β ψ n) 1 (loc 0 B)) atTop
      (𝓝 (Boundary.expectation (fieldAt η β hψ.herm false)
        (attachment β O ψ 0) (1 ⊗ₖ B) O 0 0)) := by
    refine ht.congr fun n => ?_
    rw [← measured_eq,measured,Complex.ofReal_zero,zero_smul,add_zero,zero_smul,add_zero,
      free_pair ho hψ,gibbs_one _ _ (by rw [conjTranspose_neg,ho]),one_mul]
  rwa [Kpz.ThermalOrder.endMean,hm.limUnder_eq]

variable {ι : Type} [Fintype ι]

/-- The response parameter occurs in both factors of this product. -/
def independent (η : Bond d) (β : ℝ) (P : Matrix α α ℂ) (ψ : One d)
    (Q : Matrix α α ℂ) (q : One d) (A : ι → Matrix α α ℂ) (B : ι → One d) (v : ℝ) :=
  ∑ i, gibbs (-(P + (v:ℂ) • Q)) 1 (A i) *
    Kpz.ThermalOrder.endMean η β (vary ψ q v) (B i)

theorem detached_mean (hP : Pᴴ = P) (hQ : Qᴴ = Q)
    (hψ : Admissible η ψ) (hq : Admissible η q) (β : ℝ)
    (A : ι → Matrix α α ℂ) (B : ι → One d) :
    endMean η β P ψ 0 (∑ i, A i ⊗ₖ B i) Q q = independent η β P ψ Q q A B := by
  funext v
  have hh : (P + (v:ℂ) • Q)ᴴ = P + (v:ℂ) • Q := by
    rw [conjTranspose_add,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,hP,hQ]
  have hp := vary_admissible hψ hq v
  have ht := tendsto_finsetSum (univ : Finset ι) fun i _ =>
    (physical_limit hp β (B i)).const_mul (gibbs (-(P + (v:ℂ) • Q)) 1 (A i))
  refine Tendsto.limUnder_eq (ht.congr fun n => ?_)
  rw [measured,map_sum,gibbs_sum]
  exact sum_congr rfl fun i _ => (free_pair hh hp _ _ β n).symm


end Kpz.Ballistic
