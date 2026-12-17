import Kpz.ThermalCurrent.VertexLaurentProduct

/-!
# The Casimir on matrix entries and on old words

A rotated coefficient commutes with the sum of the physical and
earlier generators. Acting with the negative physical generator
therefore differentiates the earlier register. The product and
adjoint rules propagate this identity to every monomial.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Profile
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent.Laurent

universe u

variable {I : Type u} {α β : I → Type}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] [∀ i, Nonempty (β i)]
    {d N k l n m p : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.Lax Kpz.ThermalTransport.Auxiliary

variable {B : ∀ i, Series (α i) d} {M : Exchange α β}
    {X Y Z : Family (Pair α β)} {ε : Scale I}

variable {τ : Scale I} {J : Noise τ β N} {P Q : Data α N}

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {A D L : Table α ι} {R S T : Table β ι}
    {U W H : Table (Pair α β) ι}

variable {D E : Fin N → Mat ι} {c : I → ℂ}

def differentiate (T : Fin N → Family α) (X : Family α) : Data α N where
  val := X
  grad a := T a*X-X*T a
  lap := ∑ a, (T a*(T a*X-X*T a)-(T a*X-X*T a)*T a)

namespace differentiate

variable {T : Fin N → Family α} {Z W : Family α}

lemma one : differentiate T 1 = ⟨1,fun _ => 0,0⟩ := by
  simp [differentiate]

lemma prod (Z W : Family α) :
    differentiate T (Z*W) = (differentiate T Z).prod (differentiate T W) := by
  unfold differentiate Data.prod
  congr 1
  · funext a
    noncomm_ring
  simp only [Finset.sum_mul, Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  noncomm_ring

lemma adj (ht : ∀ a, dagger (T a) = T a) (Z : Family α) :
    differentiate T (dagger Z) = (differentiate T Z).adj := by
  have hs (f : Fin N → Family α) :
      dagger (∑ a, f a) = ∑ a, dagger (f a) := by
    ext1 i
    simp only [dagger,Finset.sum_apply,conjTranspose_sum]
  simp only [differentiate,Data.adj,hs,dagger_mul,dagger_sub,ht]
  congr 1
  · funext a
    abel
  apply Finset.sum_congr rfl
  intro a _
  noncomm_ring

private lemma commute_ad {R : Type*} [Ring R] (t d A : R) (h : t*d = d*t) :
    t*(d*A-A*d)-(d*A-A*d)*t = d*(t*A-A*t)-(t*A-A*t)*d := by
  simp only [mul_sub,sub_mul,mul_assoc]
  rw [← mul_assoc t d,h,mul_assoc d t]
  abel

lemma entry (ha : ∀ a, Matrix.scalar ι (T a)*A - A*Matrix.scalar ι (T a) =
    fixed α (D a)*A-A*fixed α (D a)) (i j : ι) :
    differentiate T (A i j) = entryData D A i j := by
  have hg (a : Fin N) :
      T a*A i j-A i j*T a = (fixed α (D a)*A-A*fixed α (D a)) i j := by
    rw [← ha,Matrix.sub_apply,Matrix.scalar_apply,Matrix.diagonal_mul,Matrix.mul_diagonal]
  have hl (a : Fin N) :
      T a*(T a*A i j-A i j*T a)-(T a*A i j-A i j*T a)*T a =
      (fixed α (D a)*(fixed α (D a)*A-A*fixed α (D a))-
        (fixed α (D a)*A-A*fixed α (D a))*fixed α (D a)) i j := by
    let t := Matrix.scalar ι (T a)
    let d := fixed α (D a)
    have h' := commute_ad t d A (scalar_fixed _ _)
    change _ = (d*(d*A-A*d)-(d*A-A*d)*d) i j
    have hh : t*A-A*t=d*A-A*d := ha a
    rw [hh] at h'
    rw [← h',hg,Matrix.sub_apply]
    change T a*(d*A-A*d) i j-(d*A-A*d) i j*T a =
      (Matrix.scalar ι (T a)*(d*A-A*d)) i j-((d*A-A*d)*Matrix.scalar ι (T a)) i j
    rw [Matrix.scalar_apply,diagonal_mul,mul_diagonal]
  unfold differentiate entryData
  congr 1
  · exact funext hg
  rw [Matrix.sum_apply]
  exact Finset.sum_congr rfl fun a _ => hl a

end differentiate

lemma tokens_clean {w : List (Index d)} (hw : Valid w) :
    Clean B M (weight Index.degree w) (left β (tokens B w)) := by
  induction w with
  | nil => rw [tokens_nil,map_one]; exact .one
  | cons a w ih =>
    rw [tokens_cons,map_mul,weight_cons]
    exact (Span.old a (hw a List.mem_cons_self)).mul
      (ih fun b hb => hw b (List.mem_cons_of_mem _ hb))

lemma Expansion.clean (hx : Homogeneous B τ k n X) (M : Exchange α β) :
    Clean B M k X := by
  induction hx with
  | term w hw h₁ hf =>
    exact ((tokens_clean hw).mul (Span.free hf.uniform)).mono (by change _ = k at h₁; omega)
  | add _ _ x y => exact x.add y
  | zero => exact .zero

def Approx (B : ∀ i, Series (α i) d) (M : Exchange α β) (J : Noise τ β N)
    (k : ℕ) (P : Data α N) (Y : Family (Pair α β)) :=
  ∃ X, Jet B J k P X ∧ Dirty B M (k+1) (Y-X)

namespace Approx

lemma prod (hx : Approx B M J k P X) (hy : Approx B M J l Q Y) :
    Approx B M J (k+l) (P.prod Q) (X*Y) := by
  obtain ⟨A,hA,hX⟩ := hx
  obtain ⟨C,hC,hY⟩ := hy
  have hv : Dirty B M l Y := by
    have h := (hY.mono (by omega : l ≤ l+1)).add (hC.full.clean M).dirty
    rwa [sub_add_cancel] at h
  refine ⟨A*C,hA.prod hC,?_⟩
  rw [show X*Y-A*C = (X-A)*Y+A*(Y-C) by noncomm_ring]
  exact ((hX.mul hv).mono (by omega)).add (((hA.full.clean M).dirty.mul hY).mono (by omega))

lemma adj (hx : Approx B M J k P X) : Approx B M J k P.adj (dagger X) := by
  obtain ⟨Y,hY,hX⟩ := hx
  exact ⟨_,hY.adj,by rw [← dagger_sub]; exact hX.star⟩

lemma one {T : Fin N → Family α} : Approx B M J 0 (differentiate T 1) 1 := by
  rw [differentiate.one]
  refine ⟨1,⟨?_,?_,?_,?_⟩,by rw [sub_self]; exact .zero⟩
  · change Homogeneous B τ 0 0 (left β 1)
    simpa only [tokens_nil] using (Expansion.raw (B := B) (β := β) (τ := τ)
      (w := []) (g := (· = 0)) (by simp [Valid]) rfl)
  · simp only [Noise.first,map_zero,zero_mul,sum_const_zero]
    exact .zero
  · simp only [Noise.first,map_zero,map_one,zero_mul,sum_const_zero,sub_self]
    exact .zero
  · have hE : expect (1:Family (Pair α β)) = 1 := by
      simpa only [map_one] using expect_old (β:=β) (1:Family α)
    simp only [Noise.second,map_zero,map_one,hE,smul_zero,sub_self]
    exact .zero

end Approx
end Kpz.ThermalCurrent.Laurent
