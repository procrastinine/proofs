import Kpz.ThermalPressure.KernelShift

/-!
# Polynomials in the rows

Finite combinations of products of rows and of adjoint rows form an
algebra of commuting operators. Bounds on the number of factors and on
the total weight are preserved by sums and products, and applying such a
polynomial to a local vector gives a word sum.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy MeasureTheory
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology ContDiff
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ThermalPressure.Kernel

section Poly
open Kpz.Profile Kpz.Profile.Scatter.Cell Kpz.Profile.Scatter
open Kpz.ThermalDefect.Slots Kpz.ThermalDefect.Slots.Rectangular
open Kpz.Profile.Scatter.RectangleModule Joint

variable {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  {hS : IsDefiningSU S} {site : RowIndex d}
  {D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1)}
  {F : PhysicalFamily (square D hS (rank_bound site)) site}
  {m : ℕ} [NeZero m] {c : Flows} {hc : Periodic.width c + 1 ≤ m}
  {g : GibbsLimit ((square D hS (rank_bound site)).cellEnergy hc) 1} {v : Fin n → ℝ}

namespace Rows
variable (X : FamilyRows hS D F hc g v)

/-- Finite combinations of products of rows and of adjoint rows, with at most `k` factors in
each product and total weight at most `Wt`. -/
def WordPoly (k : ℕ) (Wt : ℝ) (P : g.form.H →L[ℂ] g.form.H) : Prop :=
  ∃ (N : ℕ) (a : Fin N → ℂ) (l l' : Fin N → List (RowIndex d × ℝ)),
    P = ∑ j, a j • ((X.along (l' j)).adjoint * X.along (l j)) ∧
    ∑ j, ‖a j‖ ≤ Wt ∧ ∀ j, (l j).length + (l' j).length ≤ k

lemma along_append (l l' : List (RowIndex d × ℝ)) : X.along (l ++ l') = X.along l * X.along l' := by
  rw [along,along,along,List.map_append,List.prod_append]

lemma WordPoly.mono {k k' : ℕ} {Wt Wt' : ℝ} {P : g.form.H →L[ℂ] g.form.H}
    (h : X.WordPoly k Wt P) (hk : k ≤ k') (hW : Wt ≤ Wt') : X.WordPoly k' Wt' P := by
  obtain ⟨N,a,l,l',rfl,ha,hl⟩ := h
  exact ⟨N,a,l,l',rfl,ha.trans hW,fun j => (hl j).trans hk⟩

lemma WordPoly.zero : X.WordPoly 0 0 0 :=
  ⟨0,Fin.elim0,Fin.elim0,Fin.elim0,by simp,by simp,fun j => j.elim0⟩

lemma WordPoly.word (l l' : List (RowIndex d × ℝ)) :
    X.WordPoly (l.length + l'.length) 1 ((X.along l').adjoint * X.along l) :=
  ⟨1,fun _ => 1,fun _ => l,fun _ => l',by simp,by simp,fun _ => le_rfl⟩

lemma WordPoly.smul {k : ℕ} {Wt : ℝ} {P : g.form.H →L[ℂ] g.form.H} (h : X.WordPoly k Wt P)
    (z : ℂ) : X.WordPoly k (‖z‖ * Wt) (z • P) := by
  obtain ⟨N,a,l,l',rfl,ha,hl⟩ := h
  refine ⟨N,fun j => z * a j,l,l',?_,?_,hl⟩
  · rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_smul]
  · simp only [norm_mul,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ha (norm_nonneg _)

lemma WordPoly.add {k : ℕ} {W₁ W₂ : ℝ} {P Q : g.form.H →L[ℂ] g.form.H} (h₁ : X.WordPoly k W₁ P)
    (h₂ : X.WordPoly k W₂ Q) : X.WordPoly k (W₁ + W₂) (P + Q) := by
  obtain ⟨N,a,l,l',rfl,ha,hl⟩ := h₁
  obtain ⟨N',a',k₁,k₁',rfl,ha',hk⟩ := h₂
  refine ⟨N + N',Fin.append a a',Fin.append l k₁,Fin.append l' k₁',?_,?_,?_⟩
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right]
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right]
    linarith
  · intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Fin.append_left]; exact hl j
    · simp only [Fin.append_right]; exact hk j


lemma words_commute (l l' : List (RowIndex d × ℝ)) : Commute (X.along l) (X.along l') := by
  refine Commute.list_prod_left _ _ fun T hT => ?_
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hT
  refine Commute.list_prod_right _ _ fun T' hT' => ?_
  obtain ⟨b',_,rfl⟩ := List.mem_map.mp hT'
  exact X.commute _ _ _ _

lemma word_mul (hv : v ≠ 0) (l₁ l₁' l₂ l₂' : List (RowIndex d × ℝ)) :
    ((X.along l₁').adjoint * X.along l₁) * ((X.along l₂').adjoint * X.along l₂) =
      (X.along (l₁' ++ l₂')).adjoint * X.along (l₁ ++ l₂) := by
  have hc : Commute (X.along l₁) (star (X.along l₂')) :=
    (star_commute (X.along_unitary hv l₂') (X.words_commute l₂' l₁)).symm
  have hc' : Commute (star (X.along l₁')) (star (X.along l₂')) :=
    (X.words_commute l₁' l₂').star_star
  simp only [← ContinuousLinearMap.star_eq_adjoint]
  rw [X.along_append,X.along_append,star_mul]
  calc star (X.along l₁') * X.along l₁ * (star (X.along l₂') * X.along l₂)
      = star (X.along l₁') * (X.along l₁ * star (X.along l₂')) * X.along l₂ := by
        simp only [mul_assoc]
    _ = star (X.along l₁') * (star (X.along l₂') * X.along l₁) * X.along l₂ := by rw [hc.eq]
    _ = (star (X.along l₁') * star (X.along l₂')) * (X.along l₁ * X.along l₂) := by
        simp only [mul_assoc]
    _ = (star (X.along l₂') * star (X.along l₁')) * (X.along l₁ * X.along l₂) := by rw [hc'.eq]

lemma WordPoly.mul (hv : v ≠ 0) {k₁ k₂ : ℕ} {W₁ W₂ : ℝ} {P Q : g.form.H →L[ℂ] g.form.H}
    (h₁ : X.WordPoly k₁ W₁ P) (h₂ : X.WordPoly k₂ W₂ Q) (hW₁ : 0 ≤ W₁) :
    X.WordPoly (k₁ + k₂) (W₁ * W₂) (P * Q) := by
  obtain ⟨N,a,l,l',rfl,ha,hl⟩ := h₁
  obtain ⟨N',a',k,k',rfl,ha',hk⟩ := h₂
  let e := finProdFinEquiv (m:=N) (n:=N')
  refine ⟨N * N',fun j => a (e.symm j).1 * a' (e.symm j).2,fun j => l (e.symm j).1 ++ k (e.symm j).2,
    fun j => l' (e.symm j).1 ++ k' (e.symm j).2,?_,?_,?_⟩
  · rw [Finset.sum_mul_sum]
    simp only [smul_mul_smul_comm]
    rw [← Finset.sum_product',Finset.univ_product_univ]
    refine Fintype.sum_equiv e _ _ fun x => ?_
    simp only [Equiv.symm_apply_apply]
    rw [X.word_mul hv]
  · have h₀ : ∑ j, ‖a (e.symm j).1 * a' (e.symm j).2‖ = (∑ j, ‖a j‖) * ∑ j, ‖a' j‖ := by
      rw [Finset.sum_mul_sum,← Finset.sum_product',Finset.univ_product_univ]
      refine (Fintype.sum_equiv e _ _ fun x => ?_).symm
      simp only [Equiv.symm_apply_apply,norm_mul]
    rw [h₀]
    exact mul_le_mul ha ha' (Finset.sum_nonneg fun _ _ => norm_nonneg _) hW₁
  · intro j
    simp only [List.length_append]
    have := hl (e.symm j).1
    have := hk (e.symm j).2
    omega

/-- A word polynomial applied to a local vector is a word sum. -/
lemma WordPoly.apply {k : ℕ} {Wt : ℝ} {P : g.form.H →L[ℂ] g.form.H} (h : X.WordPoly k Wt P)
    {x : Loc (p^m)} {r : ℕ} (hx : Supported x r) (hx₁ : ‖x‖ ≤ 1) :
    X.WordSum k Wt r (P (g.form.embed x)) := by
  obtain ⟨N,a,l,l',rfl,ha,hl⟩ := h
  refine ⟨N,a,l,l',fun _ => x,?_,ha,hl,fun _ => hx,fun _ => hx₁⟩
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply]
  rfl

lemma WordSum.add {k : ℕ} {W₁ W₂ : ℝ} {r : ℕ} {b₁ b₂ : g.form.H} (h₁ : X.WordSum k W₁ r b₁)
    (h₂ : X.WordSum k W₂ r b₂) : X.WordSum k (W₁ + W₂) r (b₁ + b₂) := by
  obtain ⟨N,a,l,l',x,rfl,ha,hl,hx,hx₁⟩ := h₁
  obtain ⟨N',a',k₁,k₁',x',rfl,ha',hk,hx',hx₁'⟩ := h₂
  refine ⟨N + N',Fin.append a a',Fin.append l k₁,Fin.append l' k₁',Fin.append x x',?_,?_,?_,?_,?_⟩
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right]
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right]
    linarith
  · intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Fin.append_left]; exact hl j
    · simp only [Fin.append_right]; exact hk j
  · intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Fin.append_left]; exact hx j
    · simp only [Fin.append_right]; exact hx' j
  · intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Fin.append_left]; exact hx₁ j
    · simp only [Fin.append_right]; exact hx₁' j

end Rows

end Poly

end Kpz.ThermalPressure.Kernel
