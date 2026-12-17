import Kpz.Yangian.TripleGates
import Kpz.Yangian.WordReduction

/-!
# Two coincident evaluation parameters

In a three-site intertwining equation, moving the first rapidity
alone distinguishes the first spin from the other two. A partial
trace over that spin gives an additional equation independent of
its rapidity. On the commutant of the first spin, the equation is
precisely commutation with the oriented pair of the remaining spins.
Together these equations determine a continuous intertwiner up to
its trace, including at coincident parameters.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.CurrentBound
open scoped Kronecker

namespace Kpz.Yangian

variable {N d : ℕ} {G : LieAlg N} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {A : Rep G ι} {V : Rep G (Fin d)}

namespace Coincident

variable (A V)

/-- Ordered terms that change sign when the auxiliary site passes
the two physical sites. -/
def crossing (a : Fin N) : TripleM ι (Fin d) (Fin d) :=
  twist G (leg₁ A) (leg₂ V) a + twist G (leg₁ A) (leg₃ V) a

/-- The physical pair keeps its order throughout the passage. -/
def fixed (a : Fin N) : TripleM ι (Fin d) (Fin d) :=
  twist G (leg₂ V) (leg₃ V) a

def before (a : Fin N) : TripleM ι (Fin d) (Fin d) :=
  crossing A V a + fixed (ι := ι) V a

def after (a : Fin N) : TripleM ι (Fin d) (Fin d) :=
  -crossing A V a + fixed (ι := ι) V a

lemma oriented_twist (a : Fin N) :
    twist G (siteL V) (siteR V) a =
      (-Complex.I/2 : ℂ) • oriented V (V.T a) := by
  have hc : adM (coupling V) (V.T a ⊗ₖ (1 : One d) + 1 ⊗ₖ V.T a) = 0 :=
    ad_eq_zero (coupling_invariant V a)
  rw [map_add] at hc
  rw [← twist_pair]
  change (-Complex.I/4 : ℂ) • adM (coupling V) (_ - _) = _
  rw [siteL, siteR, map_sub, eq_neg_of_add_eq_zero_right hc, oriented_apply]
  module

lemma fixed_eq (a : Fin N) :
    fixed (ι := ι) V a =
      (1 : Mat ι) ⊗ₖ ((-Complex.I/2 : ℂ) • oriented V (V.T a)) := by
  rw [← oriented_twist]
  simp only [fixed, twist, leg₂, leg₃, siteL, siteR, ← mul_kronecker_mul, one_mul, mul_one,
    kron_sum, kronecker_smul]

lemma crossing_eq (a : Fin N) :
    crossing A V a = ∑ b, ∑ c, ((-1/2 : ℂ) * G.f a b c) •
      (A.T c ⊗ₖ total (V.T b)) := by
  simp only [crossing, twist, leg₁, leg₂, leg₃, ← mul_kronecker_mul, mul_one, one_mul,
    total_apply, kronecker_add, smul_add, Finset.sum_add_distrib]

lemma crossing_trace (a : Fin N) : trLL (crossing A V a) = 0 := by
  rw [crossing_eq]
  have hz (b c : Fin N) : trLL (A.T c ⊗ₖ total (V.T b)) = 0 := by
    change trL _ = 0
    rw [trL_kron, A.ntr_T, zero_smul]
  simp only [map_sum, map_smul, hz, smul_zero, Finset.sum_const_zero]

/-- Equations obtained by tracing over the moving site. -/
def constraint : TripleM ι (Fin d) (Fin d) →ₗ[ℂ] (Fin N → Two d) where
  toFun M a := trLL (M * before A V a - after A V a * M)
  map_add' := by
    intro D E
    ext1 a
    simp only [add_mul, mul_add, add_sub_add_comm, map_add, Pi.add_apply]
  map_smul' := by
    intro z D
    ext1 a
    simp only [smul_mul_assoc, mul_smul_comm, ← smul_sub, map_smul, Pi.smul_apply,
      RingHom.id_apply]

lemma constraint_zero (u : ℝ) (D : TripleM ι (Fin d) (Fin d))
    (hi : ∀ a, D * (before A V a + (u : ℂ) • leg₁ A a) =
      (after A V a + (u : ℂ) • leg₁ A a) * D) :
    constraint A V D = 0 := by
  funext a
  have he := congrArg trL (hi a)
  rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, trL_add, trL_add, trL_smul,
    trL_smul, leg₁, trL_kron_one_comm] at he
  change trL (_ - _) = 0
  rw [trL_sub, sub_eq_zero]
  exact add_right_cancel he

lemma fixed_trace [Nonempty ι] (a : Fin N) :
    trLL (fixed (ι := ι) V a) = (-Complex.I/2 : ℂ) • oriented V (V.T a) := by
  rw [fixed_eq]
  change trL _ = _
  rw [trL_kron, ntr_one, one_smul]

lemma constraint_on_pair [Nonempty ι] (B : Two d) (a : Fin N) :
    constraint A V ((1 : Mat ι) ⊗ₖ B) a =
      (-Complex.I/2 : ℂ) • adM B (oriented V (V.T a)) := by
  have hp : trL (before A V a) = (-Complex.I/2 : ℂ) • oriented V (V.T a) := by
    change trLL _ = _
    rw [before, map_add, crossing_trace, fixed_trace, zero_add]
  have hq : trL (after A V a) = (-Complex.I/2 : ℂ) • oriented V (V.T a) := by
    change trLL _ = _
    rw [after, map_add, map_neg, crossing_trace, fixed_trace, neg_zero, zero_add]
  change trL (((1 : Mat ι) ⊗ₖ B) * before A V a - after A V a * ((1 : Mat ι) ⊗ₖ B)) = _
  rw [trL_sub, trL_one_kron_mul, trL_mul_one_kron, hp, hq, mul_smul_comm,
    smul_mul_assoc, ← smul_sub, ad_apply]

theorem separates [Nonempty ι] [NeZero d] (D : TripleM ι (Fin d) (Fin d))
    (hp : constraint A V D = 0) (ht : trace D = 0)
    (hs : ∀ a, adM (spinTotal A V V a) D = 0) (ha : ∀ a, adM (leg₁ A a) D = 0) : D = 0 := by
  obtain ⟨B,rfl⟩ := first_commutant A D fun a => (sub_eq_zero.mp (ha a)).symm
  have hi : Invariant V B := by
    intro a
    have hh := ad_eq_zero (sub_eq_zero.mp (hs a)).symm
    have h₁ := ad_eq_zero (sub_eq_zero.mp (ha a)).symm
    rw [leg₁] at h₁
    rw [spinTotal, add_assoc, ← kronecker_add, map_add, h₁, zero_add, ad_apply,
      sub_eq_zero, ← mul_kronecker_mul, ← mul_kronecker_mul, one_mul] at hh
    exact kron_left_injective hh
  obtain ⟨z,hz⟩ := hi.scalar_of_comm_oriented fun a => by
    have hb := congrFun hp a
    rw [constraint_on_pair, Pi.zero_apply] at hb
    exact (smul_eq_zero.mp hb).resolve_left (by simp)
  rw [hz, kronecker_smul, one_kronecker_one] at ht ⊢
  rw [trace_smul, trace_one, smul_eq_mul] at ht
  rw [(mul_eq_zero.mp ht).resolve_right (by exact_mod_cast Fintype.card_pos.ne'), zero_smul]

theorem zero [Nonempty ι] [NeZero d] {D : ℝ → TripleM ι (Fin d) (Fin d)}
    (hd : Continuous D) (ht : ∀ u, trace (D u) = 0)
    (hs : ∀ u a, adM (spinTotal A V V a) (D u) = 0)
    (hi : ∀ u a, D u * (before A V a + (u : ℂ) • leg₁ A a) =
      (after A V a + (u : ℂ) • leg₁ A a) * D u) :
    D = fun _ => 0 :=
  continuous_intertwiner_zero_with (constraint A V) (separates A V) hd
    (fun u => constraint_zero A V u (D u) (hi u)) ht hs hi

end Coincident

end Kpz.Yangian
