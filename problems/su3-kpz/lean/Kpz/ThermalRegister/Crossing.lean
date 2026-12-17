import Kpz.ThermalRegister.CrossingShift

/-!
# Crossing for a general Yangian intertwiner

Transposing the auxiliary index changes its representation to the
contragredient. A rapidity z becomes −z−i C_adj/4. This relation
holds for polynomial numerators without imposing a normalization,
so it remains valid even at zeros of the original denominator.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Kronecker

namespace Kpz.ThermalRegister

variable {N : ℕ} {G : LieAlg N}
  {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  (A : Rep G α) (B : Rep G β)

open Kpz.CurrentBound

abbrev bilinear (a : Fin N) : PairM α β := Yangian.twist G (siteL A) (siteR B) a

private theorem term (X Y Z S : Mat α) (h : Commute S (Z+Y)) (hc : X*Y = Y*X)
    (f : ℂ) :
    ((-1/2:ℂ)*f) • (-(X*S) * Y) + ((-1/2:ℂ)*f) • (-(Y*S*X)) +
      (((-1/2:ℂ)*f) • (S*(X*Y)) + ((-1/2:ℂ)*f) • (X*Y*S)) =
    ((1/2:ℂ)*f) • adM X (adM Z S) := by
  have ht : adM Z S = -adM Y S := by
    have he := h.eq
    rw [mul_add, add_mul] at he
    rw [ad_apply, ad_apply]
    linear_combination (norm := module) -he
  rw [ht, map_neg, ad_apply, ad_apply, mul_sub, sub_mul, mul_assoc S Y, ← hc]
  simp only [neg_mul, mul_assoc]
  module

variable {A B} {M : PairM α β}

theorem pt_bilinear (h : ∀ a, Commute M (siteL A a + siteR B a)) (a : Fin N) :
    pt (M * bilinear A B a) + pt (bilinear A B a * M) +
      (pt M * bilinear (contra A) B a + bilinear (contra A) B a * pt M) =
    (Complex.I * G.Cadj/4) • (pt M * siteL (contra A) a - siteL (contra A) a * pt M) := by
  rw [← crossing_shift]
  simp only [bilinear, Yangian.twist, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
    smul_mul_assoc, map_sum, map_smul, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  rw [← mul_assoc M, mul_assoc (siteL A c), pt_right_out, pt_left_out,
    pt_left_in, pt_right_in]
  exact term _ _ _ _ (pt_symmetry A B M b (h b))
    (aux_site_comm ((contra A).T c) (B.T b)) _

/-- Complex spectral parameter form of the ordered two-site relation. -/
def Intertwines (A : Rep G α) (B : Rep G β) (z : ℂ) (M : PairM α β) :=
  (∀ a, Commute M (siteL A a + siteR B a)) ∧ ∀ a,
    M * (z • siteL A a + bilinear A B a) = (z • siteL A a - bilinear A B a) * M

theorem intertwines_real {u : ℝ} (h : GateAt A B u M) : Intertwines A B u M := by
  refine ⟨h.total, fun a => ?_⟩
  have h' : GateAt A B (u - 0) M := by simpa
  simpa only [Complex.ofReal_zero, zero_smul, add_zero] using
    h'.exchange (u:=u) (v:=0) a

theorem Intertwines.real {u : ℝ} (h : Intertwines A B u M) : GateAt A B u M := by
  refine ⟨h.1,fun a => ?_⟩
  have hi := h.2 a
  rw [bilinear, ← twist_pair] at hi
  have ht := (h.1 a).eq
  simp only [pairY, mul_add, mul_sub, add_mul, sub_mul,
    mul_smul_comm, smul_mul_assoc] at hi ht ⊢
  linear_combination (norm := module) (2:ℂ) • hi - (u:ℂ) • ht

def shifted (G : LieAlg N) (z : ℂ) := -z - Complex.I * G.Cadj/4

theorem shifted_involutive (z : ℂ) : shifted G (shifted G z) = z := by
  unfold shifted
  ring

theorem Intertwines.transpose {z : ℂ} (h : Intertwines A B z M) :
    Intertwines (contra A) B (shifted G z) (pt M) := by
  refine ⟨fun a => pt_symmetry A B M a (h.1 a),fun a => ?_⟩
  have he := congrArg pt (h.2 a)
  rw [mul_add, sub_mul, mul_smul_comm, smul_mul_assoc, map_add, map_sub, map_smul,
    map_smul, pt_left_out, pt_left_in] at he
  rw [mul_add, sub_mul, mul_smul_comm, smul_mul_assoc, shifted]
  linear_combination (norm := module) pt_bilinear h.1 a - he

end Kpz.ThermalRegister
