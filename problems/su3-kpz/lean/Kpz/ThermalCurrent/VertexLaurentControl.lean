import Kpz.ThermalCurrent.VertexLaurentRead

/-!
# Uniform bounds on the coefficients of the recurrence

After fixing a degree cutoff, each term either belongs to the finite
collection of words or already satisfies the required trace estimate.
The constants here are independent of the choice of the probe.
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

lemma single_scale (a b : ι) (z : I → ℂ) (X : Family α) :
    Matrix.single a b (z • X) = z • Matrix.single a b X := by
  ext i j : 1
  simp [Matrix.single_apply]

lemma Probe.token_bound (φ : Probe M T D R χ t) (n : ℕ) (a b : ι)
    (X : Family α) : ‖φ.eval n (Matrix.single a b X)‖ ≤ normalizedHS (left β X t) := by
  simpa only [traceOut_old] using φ.hs n a b (left β X)

lemma tokens_bounded (hb : Moments B ε) (hw : Valid w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : I) (φ : Probe M T D R χ t) (n : ℕ) (a b : ι),
      ‖φ.eval n (Matrix.single a b (tokens B w))‖ ≤ C*ε.value t ^ weight Index.degree w := by
  obtain ⟨C,hC,hv⟩ := ((moments_word hb hw).left (β := β)).hs
  exact ⟨C,hC,fun t φ n a b => (φ.token_bound n a b _).trans (hv t)⟩

lemma tokens_initial (hb : Moments B ε) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : I) (φ : Probe M T D R χ t) (k : ℕ), Controls B p k φ 0 C := by
  have ht : ∃ C : ℝ, 0 ≤ C ∧ ∀ w, Valid w → weight Index.degree w < p →
      ∀ (t : I) (φ : Probe M T D R χ t) (a b : ι),
        ‖φ.eval 0 (Matrix.single a b (tokens B w))‖ ≤ C := by
    refine choose_words ?_ ?_
    · intro w hw _
      obtain ⟨C,hC,hv⟩ := tokens_bounded (M:=M) (T:=T) (D:=D) (R:=R) (χ:=χ) hb hw
      refine ⟨C,hC,fun t φ a b => (hv t φ 0 a b).trans ?_⟩
      exact mul_le_of_le_one_right hC (pow_le_one₀ (ε.pos t).le (ε.small t))
    exact fun _ _ _ _ hxy hx t φ a b => (hx t φ a b).trans hxy
  obtain ⟨C,hC,hv⟩ := ht
  exact ⟨C,hC,fun t φ _ w hw _ hlt => hv w hw hlt t φ⟩

lemma Expansion.controlled {f : ℕ → Prop}
    (hx : Expansion B τ f m X) (hb : Moments B ε) (hg : ∀ j, f j → k ≤ j) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : I) (φ : Probe M T D R χ t) (n : ℕ) (a b : ι) (u : ℝ),
      0 ≤ u → Controls B p k φ n u →
      ‖φ.eval n (Matrix.single a b (traceOut X))‖ ≤
        C * (τ.value t ^ m * (u + ε.value t ^ p)) := by
  induction hx with
  | zero =>
    exact ⟨0,le_rfl,fun _ _ _ _ _ _ _ _ => by simp⟩
  | add _ _ x y =>
    obtain ⟨C,hC,hx⟩ := x
    obtain ⟨E,hE,hy⟩ := y
    refine ⟨C+E,add_nonneg hC hE,fun t φ n a b u hu h => ?_⟩
    rw [map_add,Matrix.single_add,map_add,add_mul]
    exact (norm_add_le ..).trans (add_le_add (hx t φ n a b u hu h) (hy t φ n a b u hu h))
  | @term w hw hd Y hY =>
    obtain ⟨C,hC,hc⟩ := hY.mean
    obtain ⟨E,hE,he⟩ := tokens_bounded (M:=M) (T:=T) (D:=D) (R:=R) (χ:=χ) hb hw
    refine ⟨C*(1+E),by positivity,fun t φ n a b u hu h => ?_⟩
    have hε := ε.pos t
    have hτ := τ.pos t
    rw [traceOut_product,single_scale,φ.scale,norm_mul,
      mul_mul_mul_comm C]
    refine mul_le_mul (hc t) ?_ (norm_nonneg _) (by positivity)
    by_cases hlt : weight Index.degree w < p
    · refine (h w hw (hg _ hd) hlt a b).trans ?_
      nlinarith [pow_nonneg hε.le p,mul_nonneg hE (pow_nonneg hε.le p)]
    · refine (he t φ n a b).trans ?_
      have hp := pow_le_pow_of_le_one hε.le (ε.small t) (le_of_not_gt hlt)
      nlinarith [mul_le_mul_of_nonneg_left hp hE,pow_nonneg hε.le p]

lemma Span.tail_bound (hx : Dirty B M p X) (hb : Moments B ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : I) (φ : Probe M T D R χ t) (n : ℕ) (a b : ι),
      ‖φ.eval n (Matrix.single a b (traceOut X))‖ ≤ C * ε.value t ^ p := by
  obtain ⟨C,hC,hv⟩ := (hx.order hb).hs
  exact ⟨C,hC,fun t φ n a b => (φ.hs n a b _).trans (hv t)⟩

end Kpz.ThermalCurrent.Laurent
