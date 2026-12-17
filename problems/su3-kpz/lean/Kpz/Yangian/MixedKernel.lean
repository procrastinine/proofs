import Kpz.Yangian.MixedConstraints

/-!
# A common physical exchange gives a nonzero auxiliary exchange

Every limiting direction in the range of the linear system is a
simultaneous commutator. Thus the range cannot gain a dimension at
large separation. The quadratic pencil argument carries existence
of a nonzero solution to every separation.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.CurrentBound
open scoped Kronecker

namespace Kpz.Yangian.Mixed

variable {α β γ : Type} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
  {I J : Type}

open Kpz.Profile.Cut

variable {N : ℕ} {G : LieAlg N} {V : Rep G γ}

namespace Row

variable (A : Row V α) (B : Row V β)

open Filter Topology
open scoped Matrix.Norms.Operator

lemma at_origin (X : A.Joint B) (x : ℝ) :
    Coeff.atA 0 x (A.system B 0 X).1 = adM (A.M B X) (A.first x) ∧
    Coeff.atB 0 x (A.system B 0 X).1 = adM (A.M B X) (B.second x) ∧
    Coeff.atA 0 x (A.system B 0 X).2 = adM (A.M B X) (A.first x)ᴴ ∧
    Coeff.atB 0 x (A.system B 0 X).2 = adM (A.M B X) (B.second x)ᴴ := by
  simp only [value_A,value_B,dual_A,dual_B,farA_zero,farB_zero,mul_one,one_mul,
    ad_apply,and_self]

lemma in_range {z : Record α β γ} (X : A.Joint B)
    (h₁ : ∀ x, Coeff.atA 0 x z.1 = adM (A.M B X) (A.first x))
    (h₂ : ∀ x, Coeff.atB 0 x z.1 = adM (A.M B X) (B.second x))
    (h₃ : ∀ x, Coeff.atA 0 x z.2 = adM (A.M B X) (A.first x)ᴴ)
    (h₄ : ∀ x, Coeff.atB 0 x z.2 = adM (A.M B X) (B.second x)ᴴ) :
    z ∈ LinearMap.range (A.system B 0) :=
  ⟨X,Prod.ext (Coeff.ext (fun x => (A.at_origin B X x).1.trans (h₁ x).symm)
    (fun x => (A.at_origin B X x).2.1.trans (h₂ x).symm))
    (Coeff.ext (fun x => (A.at_origin B X x).2.2.1.trans (h₃ x).symm)
    (fun x => (A.at_origin B X x).2.2.2.trans (h₄ x).symm))⟩

lemma identity : A.system B 0 1 = 0 := by
  have hi : A.M B 1 = 1 := map_one _
  apply Prod.ext <;> apply Coeff.ext <;> intro x <;>
    simp only [value_A,value_B,dual_A,dual_B,farA_zero,farB_zero,hi,mul_one,one_mul,sub_self,
      Prod.fst_zero,Prod.snd_zero,Coeff.nil_A,Coeff.nil_B]

lemma variations {t : ℕ → ℝ} (ht : ∀ n, 0 < t n) (ht' : Tendsto t atTop (𝓝 0))
    (X : ℕ → A.Joint B) {z : Record α β γ}
    (hz : Tendsto (fun n => A.system B (t n) (X n)) atTop (𝓝 z)) :
    Variation (A.total B) A.first (fun x => Coeff.atA 0 x z.1) (fun x => Coeff.atA 0 x z.2) ∧
    Variation (A.total B) B.second (fun x => Coeff.atB 0 x z.1) (fun x => Coeff.atB 0 x z.2) := by
  have h₁ (x) := Constraints.limit (fun n => A.conditions_A B (ht n).ne' x (X n))
    (A.ordered_A B ht' x).1 (A.ordered_A B ht' x).2
    (Coeff.limit_A ht' ((continuous_fst.tendsto z).comp hz) x)
    (Coeff.limit_A ht' ((continuous_snd.tendsto z).comp hz) x)
  have h₂ (x) := Constraints.limit (fun n => A.conditions_B B (ht n).ne' x (X n))
    (A.ordered_B B ht' x).1 (A.ordered_B B ht' x).2
    (Coeff.limit_B ht' ((continuous_fst.tendsto z).comp hz) x)
    (Coeff.limit_B ht' ((continuous_snd.tendsto z).comp hz) x)
  exact ⟨⟨Coeff.affine_A _,Coeff.affine_A _,fun x => (h₁ x).symmetry,
    fun x => (h₁ x).trace_zero,fun x => (h₁ x).unit⟩,
    ⟨Coeff.affine_B _,Coeff.affine_B _,fun x => (h₂ x).symmetry,
    fun x => (h₂ x).trace_zero,fun x => (h₂ x).unit⟩⟩

variable [Nonempty α] [Nonempty β] [Nonempty γ]

omit [Nonempty γ] in
lemma kernel_origin (X : A.Joint B) (hx : A.system B 0 X = 0) :
    ∃ z : ℂ, X.val = z • 1 := by
  apply joint A.simple B.simple
  · intro x
    apply sub_eq_zero.mp
    rw [← ad_apply,← (A.at_origin B X x).1,hx,Prod.fst_zero,Coeff.nil_A]
  · intro x
    apply sub_eq_zero.mp
    rw [← ad_apply,← (A.at_origin B X x).2.1,hx,Prod.fst_zero,Coeff.nil_B]

variable {A B} {R : ℝ → PairM γ γ}

theorem CommonExchange.closed (h : A.CommonExchange B R) (ha : A.Rigid) (hb : B.Rigid) :
    QuadraticFamily.ClosedLimit (A.system B) := by
  intro t X z ht ht' hz
  obtain ⟨hc,hd⟩ := A.variations B ht ht' X hz
  obtain ⟨Y,hy,h₁,h₂,h₃,h₄⟩ := A.infinitesimal B ha hb hc hd
    (Coeff.opposed z.1) (h.compatible ht ht' X hz)
  exact A.in_range B ⟨Y,(A.mem_joint B).mpr hy⟩ h₁ h₂ h₃ h₄

theorem CommonExchange.kernel (h : A.CommonExchange B R) (ha : A.Rigid) (hb : B.Rigid) (t : ℝ) :
    ∃ X : A.Joint B, A.system B t X = 0 ∧ X ≠ 0 :=
  (A.quadratic B).has_kernel one_ne_zero (A.identity B) (h.closed ha hb) t

end Row
end Kpz.Yangian.Mixed
