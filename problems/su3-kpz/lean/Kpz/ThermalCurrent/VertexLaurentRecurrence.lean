import Kpz.ThermalCurrent.VertexLaurentDefect

/-!
# Exponential decay up to an arbitrary relative order

After fixing the ratio of rapidity to width, a single geometric
factor suffices for all layers. Its prefactor grows as one inverse
Casimir gap per layer. The decay rate itself is independent of the
number of earlier registers.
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

def profile (p k n : ℕ) (L q z : ℝ) := L^(p-k) * (q^n+z^p)

private lemma profile_nonneg {L q z : ℝ} (hL : 1 ≤ L) (hq : 0 ≤ q) (hz : 0 ≤ z) :
    0 ≤ profile p k n L q z := by
  unfold profile
  have : 0 < L := by linarith
  positivity

private lemma profile_next {L q z : ℝ} (hL : 1 ≤ L) (hq' : q ≤ 1)
    (hz : 0 ≤ z) : q * profile p k n L q z ≤ profile p k (n+1) L q z := by
  unfold profile
  rw [mul_left_comm,pow_succ',mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_of_le_one_left (pow_nonneg hz _) hq')) (pow_nonneg (by linarith) _)

private lemma profile_bound {L q z : ℝ} (hL : 1 ≤ L) (hq : 0 ≤ q) (hz : 0 ≤ z) :
    z^p ≤ profile p k n L q z := by
  unfold profile
  have h := pow_nonneg hq n
  exact le_trans (le_add_of_nonneg_left h)
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hL))

private lemma profile_step {L q z a b C : ℝ}
    (hL : 1 ≤ L) (hq : 0 ≤ q) (hq' : q ≤ 1) (hz : 0 ≤ z) (hC : 0 ≤ C)
    (hc : (q-(a+C*b))*L ≥ 2*C) (hk : k < p) :
    a * profile p k n L q z +
      C * (b * profile p k n L q z + profile p (k+1) n L q z + z^p) ≤
        profile p k (n+1) L q z := by
  apply le_trans _ (profile_next hL hq' hz)
  have he : profile p k n L q z = L*profile p (k+1) n L q z := by
    unfold profile
    rw [show p-k = p-(k+1)+1 by omega,pow_succ',mul_assoc]
  have hv := profile_nonneg (p:=p) (k:=k+1) (n:=n) hL hq hz
  have hv' := profile_bound (p:=p) (k:=k+1) (n:=n) hL hq hz
  rw [he]
  linarith only [mul_le_mul_of_nonneg_right hc hv,mul_le_mul_of_nonneg_left hv' hC]

lemma iterate_controls (hb : Moments B ε) (hp : Passage B M J T V₀ R₀ c₀)
    (hr : Sweep B M J D R c) (χ : ℝ) (p : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (t : I) (φ : Probe M T D R χ t) (L q : ℝ),
      C ≤ L → 0 ≤ q → q ≤ 1 →
      (q-(‖1+J.μ t*(χ:ℂ)‖ + C*τ.value t^3))*L ≥ 2*C →
      ∀ k n, Controls B p k φ n (profile p k n L q (ε.value t)) := by
  obtain ⟨C,hC,hE⟩ := error_uniform (χ:=χ) hb hp hr p
  obtain ⟨A,hA,hI⟩ := tokens_initial (M:=M) (T:=T) (D:=D) (R:=R) (χ:=χ) hb p
  let H := 1+A+C
  have hH : 1 ≤ H := by unfold H; linarith
  have hC' : C ≤ H := by unfold H; linarith
  refine ⟨H,hH,fun t φ L q hL hq hq' hgap k n => ?_⟩
  have hL' := hH.trans hL
  have hz := (ε.pos t).le
  induction n generalizing k with
  | zero =>
    intro w hw hk hlt i j
    apply (hI t φ k w hw hk hlt i j).trans
    unfold profile
    rw [pow_zero]
    have ha : A ≤ L := by unfold H at hL; linarith
    exact ha.trans ((le_self_pow₀ hL' (by omega : p-k ≠ 0)).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (pow_nonneg hz p))))
  | succ n ih =>
    intro w hw hk hlt i j
    have hu := profile_nonneg (n:=n) (p:=p) (k:=k) hL' hq hz
    have hv := profile_nonneg (n:=n) (p:=p) (k:=k+1) hL' hq hz
    apply (φ.step_bound J n _).trans
    apply le_trans _ (profile_step hL' hq hq' hz (zero_le_one.trans hH) hgap (hk.trans_lt hlt))
    exact add_le_add
      (mul_le_mul_of_nonneg_left (ih k w hw hk hlt i j) (norm_nonneg _))
      ((hE t φ k n _ _ hu hv (ih k) (ih (k+1)) w hw hk hlt i j).trans
        (mul_le_mul_of_nonneg_right hC' (loss_nonneg τ ε p t hu hv)))

lemma controls_of_gap (hb : Moments B ε) (hp : Passage B M J T V₀ R₀ c₀)
    (hr : Sweep B M J D R c) (χ : ℝ) (p : ℕ) {g : ℝ} (hg : 0 < g) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (t : I) (φ : Probe M T D R χ t),
      C * τ.value t ≤ g/4 →
      ‖1+J.μ t*(χ:ℂ)‖ ≤ 1 - g*τ.value t^2 →
      ∀ n, Controls B p 0 φ n
        (profile p 0 n (C+8*C/(g*τ.value t^2)) (1-g*τ.value t^2/2) (ε.value t)) := by
  obtain ⟨C,hC,hU⟩ := iterate_controls hb hp hr χ p
  refine ⟨C,hC,fun t φ hτ hgap =>
    hU t φ _ _ (le_add_of_nonneg_right ?_) ?_ ?_ ?_ 0⟩
  all_goals
    have ht := τ.pos t
    have hc : 0 < C := by linarith
  · positivity
  · linarith [norm_nonneg (1+J.μ t*(χ:ℂ))]
  · linarith [show 0 ≤ g*τ.value t^2 by positivity]
  · have hgt : 0 < g*τ.value t^2 := by positivity
    calc
      _ = g*τ.value t^2/4 * (8*C/(g*τ.value t^2)) := by field_simp; ring
      _ ≤ _ := by
        apply mul_le_mul _ (le_add_of_nonneg_left hc.le) (by positivity)
        · nlinarith [mul_le_mul_of_nonneg_right hτ (sq_nonneg (τ.value t))]
        · nlinarith [mul_le_mul_of_nonneg_right hτ (sq_nonneg (τ.value t))]

end Kpz.ThermalCurrent.Laurent
