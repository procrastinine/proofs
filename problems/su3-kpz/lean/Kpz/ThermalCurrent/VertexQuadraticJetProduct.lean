import Kpz.ThermalCurrent.VertexQuadraticJets
import Kpz.ThermalCells.EndpointBound

/-!
# Spectral jets with two auxiliary commutator bounds

The derivative of a product is estimated term by term. A product
costs an additional factor of four when both commutators are retained.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

namespace Quadratic




open Kpz.ThermalRegister Kpz.ThermalRegister.Casimir

variable {M : Fin N → Mat α}

open Kpz.Lax Kpz.Setting Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary
open scoped MatrixOrder ComplexOrder InnerProductSpace

variable {ρ X Y : Mat α}



open Kpz.ThermalRegister.Response Kpz.ThermalHierarchy Kpz.ThermalTransport
open Kpz.Yangian.Cells Kpz.Yangian.Cells.Displacement

namespace Endpoint

variable {I : Type} {L : I → Mat α} {ε a b : ℝ} {m n : ℕ}


lemma smooth_sum {ι : Type} {f : ι → Mat α} {A : ι → ℝ} {S : Finset ι}
    (hf : ∀ i ∈ S, Smooth L ε (f i) (A i)) :
    Smooth L ε (∑ i ∈ S, f i) (∑ i ∈ S, A i) := by
  classical
  induction S using Finset.induction with
  | empty =>
    rw [sum_empty,sum_empty]
    exact Smooth.of_bounds (by simp) (by simp) (by simp)
  | insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (hf i (mem_insert_self ..)).add (ih fun j hj => hf j (mem_insert_of_mem hj))

lemma real_scale (hx : Smooth L ε X a) (z : ℝ) :
    Smooth L ε (z • X) (|z| * a) := by
  simpa only [Complex.coe_smul,Complex.norm_real,Real.norm_eq_abs] using hx.smul (z:ℂ)

lemma smooth_map {γ : Type} [Fintype γ] [DecidableEq γ] (M : Mat α →ₐ[ℂ] Mat γ)
    (hm : ∀ X, ‖M X‖ ≤ ‖X‖) (hx : Smooth L ε X a) :
    Smooth (fun i => M (L i)) ε (M X) a := by
  have he (i : I) (Y : Mat α) : adM (M (L i)) (M Y) = M (adM (L i) Y) := by
    rw [ad_apply,ad_apply,map_sub,map_mul,map_mul]
  refine Smooth.of_bounds ((hm _).trans hx.norm) (fun i => ?_) (fun i j => ?_)
  · rw [he]
    exact (hm _).trans (hx.first i)
  · rw [he,he,sq,mul_assoc]
    exact (hm _).trans ((hx.next j).first i)

lemma smooth_pull {γ : Type} [Fintype γ] [DecidableEq γ] (M : Mat α →ₐ[ℂ] Mat γ)
    (hm : ∀ X, ‖X‖ ≤ ‖M X‖) (hx : Smooth (fun i => M (L i)) ε (M X) a) :
    Smooth L ε X a := by
  have he (i : I) (Y : Mat α) : M (adM (L i) Y) = adM (M (L i)) (M Y) := by
    rw [ad_apply,ad_apply,map_sub,map_mul,map_mul]
  refine Smooth.of_bounds ((hm _).trans hx.norm) (fun i => (hm _).trans ?_)
    (fun i j => (hm _).trans ?_)
  · rw [he]
    exact hx.first i
  · rw [he,he,sq,mul_assoc]
    exact (hx.next j).first i

def Jets (L : I → Mat α) (ε : ℝ) (m : ℕ) (f : ℝ → Mat α) (A : ℝ) :=
  ∀ i ≤ m, Smooth L ε (BoundaryRow.jet f i) A

namespace Jets
variable {f g : ℝ → Mat α}

lemma nonneg (h : Jets L ε m f a) : 0 ≤ a := (h _ (Nat.zero_le _)).nonneg

lemma adjoint (h : Jets L ε m f a) (hl : ∀ i, (L i)ᴴ = L i) (hf : Periodic.Smooth f) :
    Jets L ε m (fun z => (f z)ᴴ) a := by
  intro i hi
  rw [BoundaryRow.jet,Periodic.iterated_star hf]
  exact (h i hi).adjoint hl

lemma mul (h : Jets L ε m f a) (k : Jets L ε m g b)
    (hf : Periodic.Smooth f) (hg : Periodic.Smooth g) (he : 0 ≤ ε) :
    Jets L ε m (fun z => f z * g z) (2^m * (4*a*b)) := by
  intro n hn
  have ha := h.nonneg
  have hb := k.nonneg
  rw [BoundaryRow.jet_mul hf hg]
  have hs (i : ℕ) (hi : i ∈ range (n+1)) :
      Smooth L ε (n.choose i • BoundaryRow.jet f i * BoundaryRow.jet g (n-i))
        ((n.choose i:ℝ) * (4*a*b)) := by
    have hh := (h i (le_trans (Nat.le_of_lt_succ (mem_range.mp hi)) hn)).mul
      (k (n-i) (le_trans (Nat.sub_le n i) hn)) he
    have hd := real_scale hh (n.choose i)
    rwa [abs_of_nonneg (Nat.cast_nonneg _),Nat.cast_smul_eq_nsmul,← smul_mul_assoc] at hd
  refine (smooth_sum hs).mono he ?_
  rw [← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose]
  push_cast
  gcongr
  norm_num

lemma ad (h : Jets L ε m f a) (k : Jets L ε m g b)
    (hf : Periodic.Smooth f) (hg : Periodic.Smooth g) (he : 0 ≤ ε)
    (hl : ∀ i, (L i)ᴴ = L i) :
    Jets L ε m (fun z => Ad (f z) (g z)) (2^m * (4 * (2^m * (4*a*b)) * a)) :=
  (h.mul k hf hg he).mul (h.adjoint hl hf) (smooth_product hf hg) (Periodic.smooth_star hf) he

lemma logarithmic (hf : Periodic.Smooth f) (he : 0 ≤ ε)
    (hl : ∀ i, (L i)ᴴ = L i) (h₀ : Smooth L ε (f 0) a)
    (h₁ : ∀ i ≤ m, Smooth L ε (BoundaryRow.jet f (i+1)) b) :
    Jets L ε m (source f) (2^m * (4*(a+b)*b)) := by
  have hd : Jets L ε m (deriv f) b := by
    intro i hi
    rw [jet_deriv]
    exact h₁ i hi
  have ht : Jets L ε m f (a+b) := by
    rintro (_|i) hi
    · rw [jet_zero]
      exact h₀.mono he (le_add_of_nonneg_right hd.nonneg)
    exact (h₁ i (Nat.le_of_succ_le hi)).mono he (le_add_of_nonneg_left h₀.nonneg)
  have hm := (ht.adjoint hl hf).mul hd (Periodic.smooth_star hf) (Periodic.smooth_deriv hf) he
  intro i hi
  unfold Displacement.source
  rw [jet_neg]
  simpa only [neg_smul,one_smul,norm_neg,norm_one,one_mul] using
    (hm i hi).smul (-1:ℂ)

end Jets
end Endpoint
end Quadratic
end Kpz.ThermalCurrent
