import Kpz.ThermalCurrent.VertexLaurentControl

/-!
# The one-step estimate at a fixed relative degree

A word of degree k is updated by the scalar Casimir factor. Its
remaining terms are bounded by the same layer with a cubic rapidity
gain, the next layer, and the discarded trace tail.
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
    {A L : Table α ι} {R S : Table β ι}
    {U W H : Table (Pair α β) ι}

variable {D E : Fin N → Mat ι} {c : I → ℂ}

variable {T : Fin N → Family α} {V₀ : Fin N → Mat (Fin d)} {R₀ : Table β (Fin d)} {c₀ : I → ℂ}

variable {χ u v : ℝ} {t : I} {w : List (Index d)}

lemma bead_single (Z : Family α) (a b : ι) :
    bead Z (Matrix.single a b 1) = Matrix.single a b Z := by
  ext i j : 1
  rw [bead_entry,fixed_apply]
  simp [Matrix.single_apply]

lemma Controls.mono {φ : Probe M T D R χ t} (hu : Controls B p k φ n u) (hl : k ≤ l) :
    Controls B p l φ n u := fun w hw hd => hu w hw (hl.trans hd)

variable (hb : Moments B ε) (hp : Passage B M J T V₀ R₀ c₀)
    (hr : Sweep B M J D R c)

def loss (τ ε : Scale I) (p : ℕ) (t : I) (u v : ℝ) :=
  τ.value t ^ 3*u + v + ε.value t ^ p

lemma loss_nonneg (τ ε : Scale I) (p : ℕ) (t : I) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ loss τ ε p t u v := by
  unfold loss
  have := τ.pos t
  have := ε.pos t
  positivity

section
include hb hp hr

lemma error_entry (hw : Valid w) (X : Mat ι) (i j : ι) (p : ℕ) :
    let k := weight Index.degree w
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : I) (φ : Probe M T D R χ t) (n : ℕ) (u v : ℝ),
      0 ≤ u → 0 ≤ v → Controls B p k φ n u → Controls B p (k+1) φ n v →
        ‖φ.eval n (Matrix.single i j (defect M J T D R (bead (tokens B w) X) i j))‖ ≤
          C * loss τ ε p t u v := by
  obtain ⟨Y,Z,W,hY,hZ,hW,he⟩ := transfer_expansion hp hr hw X i j p
  obtain ⟨C,hC,hY⟩ := hY.controlled (M:=M) (T:=T) (D:=D) (R:=R) (χ:=χ)
    (k := weight Index.degree w) hb (fun _ h => le_of_eq h.symm) p
  obtain ⟨E,hE,hZ⟩ := hZ.controlled (M:=M) (T:=T) (D:=D) (R:=R) (χ:=χ)
    (k := weight Index.degree w + 1) hb (fun _ => id) p
  obtain ⟨F,hF,hW⟩ := hW.tail_bound (T:=T) (D:=D) (R:=R) (χ:=χ) hb
  refine ⟨C+E+F,by positivity,fun t φ n u v hu hv h h' => ?_⟩
  rw [he,Matrix.single_add,Matrix.single_add,map_add,map_add,add_mul,add_mul]
  refine (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add
    ((hY t φ n i j u hu h).trans (mul_le_mul_of_nonneg_left ?_ hC))
    ((hZ t φ n i j v hv h').trans (mul_le_mul_of_nonneg_left ?_ hE))))
    ((hW t φ n i j).trans (mul_le_mul_of_nonneg_left ?_ hF)))
  · unfold loss
    have ht := pow_le_one₀ (τ.pos t).le (τ.small t) (n := 3)
    nlinarith [mul_le_mul_of_nonneg_right ht (pow_nonneg (ε.pos t).le p)]
  · unfold loss
    rw [pow_zero,one_mul]
    linarith [mul_nonneg (pow_nonneg (τ.pos t).le 3) hu]
  · unfold loss
    linarith [mul_nonneg (pow_nonneg (τ.pos t).le 3) hu]

lemma error_single (hw : Valid w) (a b : ι) (p : ℕ) :
    let k := weight Index.degree w
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : I) (φ : Probe M T D R χ t) (n : ℕ) (u v : ℝ),
      0 ≤ u → 0 ≤ v → Controls B p k φ n u → Controls B p (k+1) φ n v →
        ‖φ.eval n (defect M J T D R (Matrix.single a b (tokens B w)))‖ ≤
          C * loss τ ε p t u v := by
  choose C hC hX using fun i j => error_entry (χ:=χ) hb hp hr hw (Matrix.single a b 1) i j p
  refine ⟨∑ i, ∑ j, C i j,Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hC i j,
    fun t φ n u v hu hv h h' => ?_⟩
  rw [← bead_single,Matrix.matrix_eq_sum_single
      (defect M J T D R (bead (tokens B w) (Matrix.single a b 1))),map_sum,Finset.sum_mul]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_sum,Finset.sum_mul]
  exact (norm_sum_le ..).trans (Finset.sum_le_sum fun j _ => hX i j t φ n u v hu hv h h')

lemma error_uniform (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : I) (φ : Probe M T D R χ t) (k n : ℕ) (u v : ℝ),
      0 ≤ u → 0 ≤ v → Controls B p k φ n u → Controls B p (k+1) φ n v →
      ∀ w, Valid w → k ≤ weight Index.degree w → weight Index.degree w < p → ∀ a b,
        ‖φ.eval n (defect M J T D R (Matrix.single a b (tokens B w)))‖ ≤
          C * loss τ ε p t u v := by
  let F (w : List (Index d)) (r : ι × ι) (C : ℝ) :=
    ∀ (t : I) (φ : Probe M T D R χ t) (n : ℕ) (u v : ℝ),
    0 ≤ u → 0 ≤ v → Controls B p (weight Index.degree w) φ n u →
      Controls B p (weight Index.degree w+1) φ n v →
      ‖φ.eval n (defect M J T D R (Matrix.single r.1 r.2 (tokens B w)))‖ ≤
        C * loss τ ε p t u v
  have hm (w : List (Index d)) (r : ι × ι) (x y : ℝ) (_ : 0 ≤ x) (hxy : x ≤ y)
      (hx : F w r x) : F w r y := by
    intro t φ n u v hu hv h h'
    exact (hx t φ n u v hu hv h h').trans
      (mul_le_mul_of_nonneg_right hxy (loss_nonneg _ _ _ _ hu hv))
  obtain ⟨C,hC,hU⟩ := choose_words (p:=p) (P:=fun w C => ∀ r, F w r C)
    (fun w hw _ => uniformize (P:=F w)
      (fun r => error_single (χ:=χ) hb hp hr hw r.1 r.2 p) (hm w))
    (fun w x y h₀ hxy hx r => hm w r x y h₀ hxy (hx r))
  exact ⟨C,hC,fun t φ _ n u v hu hv h h' w hw hk hlt a b =>
    hU w hw hlt (a,b) t φ n u v hu hv (h.mono hk) (h'.mono (Nat.succ_le_succ hk))⟩

end
end Kpz.ThermalCurrent.Laurent
