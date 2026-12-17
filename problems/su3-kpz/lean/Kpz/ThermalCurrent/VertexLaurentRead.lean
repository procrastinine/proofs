import Kpz.ThermalCurrent.VertexLaurentOrbit

/-!
# Testing the transfer in a fixed Casimir eigenspace

At any cutoff there are only finitely many words of smaller degree.
A probe is a linear functional and its successive pullbacks under
the crossed transfer. We require the trace norm bound on one matrix
entry and the scalar Casimir identity for each pullback.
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

lemma finite_words (d p : ℕ) :
    Set.Finite {w : List (Index d) | Valid w ∧ weight Index.degree w < p} := by
  induction p with
  | zero =>
    simpa only [Nat.not_lt_zero,and_false,Set.ofPred_false] using
      (Set.finite_empty : Set.Finite (∅ : Set (List (Index d))))
  | succ p ih =>
    let f : Fin (p+1) × Fin d × Fin d × Bool → Index d :=
      fun u => ⟨u.1.val,u.2.1,u.2.2.1,u.2.2.2⟩
    refine ((Set.finite_range f).image2 List.cons ih |>.insert []).subset ?_
    rintro (_|⟨a,w⟩) ⟨hw,hd⟩
    · exact Set.mem_insert _ _
    have ha := hw a List.mem_cons_self
    rw [weight_cons] at hd
    exact Or.inr ⟨a,⟨(⟨a.degree,by omega⟩,a.i,a.j,a.adjoint),rfl⟩,
      w,⟨fun b hb => hw b (List.mem_cons_of_mem _ hb),by omega⟩,rfl⟩

lemma uniformize {J : Type*} [Finite J] {P : J → ℝ → Prop}
    (hp : ∀ j, ∃ C : ℝ, 0 ≤ C ∧ P j C) (hm : ∀ j, ∀ x y, 0 ≤ x → x ≤ y → P j x → P j y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j, P j C := by
  choose c hc hp using hp
  obtain ⟨M,hM⟩ := (Set.finite_range c).bddAbove
  exact ⟨max 0 M,le_max_left _ _,fun j => hm j (c j) _ (hc j)
    ((hM (Set.mem_range_self _)).trans (le_max_right _ _)) (hp j)⟩

lemma choose_words {P : List (Index d) → ℝ → Prop}
    (hp : ∀ w, Valid w → weight Index.degree w < p → ∃ C : ℝ, 0 ≤ C ∧ P w C)
    (hm : ∀ w, ∀ x y, 0 ≤ x → x ≤ y → P w x → P w y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w, Valid w → weight Index.degree w < p → P w C := by
  let _ := (finite_words d p).fintype
  obtain ⟨C,hC,hP⟩ := uniformize
    (J := {w : List (Index d) // Valid w ∧ weight Index.degree w < p})
    (P := fun w C => P w.val C)
    (fun w => hp _ w.property.1 w.property.2) (fun w => hm w.val)
  exact ⟨C,hC,fun w hw hk => hP ⟨w,hw,hk⟩⟩

structure Probe (M : Exchange α β) (T : Fin N → Family α) (D : Fin N → Mat ι)
    (R : Table β ι) (χ : ℝ) (t : I) where
  eval : ℕ → Table α ι →ₗ[ℂ] ℂ
  step : ∀ n A, eval (n+1) A = eval n (transfer M R A)
  spin : ∀ n A, eval n (totalLap T D A) = (χ:ℂ)*eval n A
  scale : ∀ n (z : I → ℂ) A, eval n (z • A) = z t * eval n A
  hs : ∀ n i j (X : Family (Pair α β)),
    ‖eval n (Matrix.single i j (traceOut X))‖ ≤ normalizedHS (X t)

def Controls (B : ∀ i, Series (α i) d) (p k : ℕ) (φ : Probe M T D R χ t)
    (n : ℕ) (u : ℝ) :=
  ∀ w : List (Index d), Valid w → k ≤ weight Index.degree w → weight Index.degree w < p →
    ∀ i j, ‖φ.eval n (Matrix.single i j (tokens B w))‖ ≤ u

def Moments (B : ∀ i, Series (α i) d) (ε : Scale I) :=
  ∀ a, Order ε a.degree (letter B a)

lemma moments_word (hb : Moments B ε) (hw : Valid w) :
    Order ε (weight Index.degree w) (tokens B w) := by
  induction w with
  | nil => exact uniform_one.order ε
  | cons a w ih =>
    rw [tokens_cons,weight_cons]
    exact (hb a).mul (ih fun b hh => hw b (List.mem_cons_of_mem _ hh))

lemma traceOut_product (Z : Family α) (Y : Family β) :
    traceOut (left β Z * right α Y) = mean Y • Z := by
  rw [traceOut_left,traceOut_fresh,mul_smul_comm,mul_one]

lemma Probe.step_bound (φ : Probe M T D R χ t) (J : Noise τ β N) (n : ℕ) (A : Table α ι) :
    ‖φ.eval (n+1) A‖ ≤ ‖1 + J.μ t * (χ:ℂ)‖ * ‖φ.eval n A‖ +
      ‖φ.eval n (defect M J T D R A)‖ := by
  rw [φ.step,defect,map_sub,map_sub,φ.scale,φ.spin,← norm_mul]
  rw [show φ.eval n (transfer M R A) - φ.eval n A - J.μ t * ((χ:ℂ)*φ.eval n A) =
      φ.eval n (transfer M R A) - (1+J.μ t*(χ:ℂ))*φ.eval n A by ring]
  simpa only [add_sub_cancel] using norm_add_le ((1+J.μ t*(χ:ℂ))*φ.eval n A)
    (φ.eval n (transfer M R A) - (1+J.μ t*(χ:ℂ))*φ.eval n A)

end Kpz.ThermalCurrent.Laurent
