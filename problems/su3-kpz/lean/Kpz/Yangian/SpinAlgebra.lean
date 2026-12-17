import Kpz.Yangian.TraceProjection
import Kpz.ThermalCurrent.AdjointBlock
import Kpz.Yangian.Tracial

/-!
# An algebra invariant under an irreducible spin

The trace projection of the spin onto a unital star algebra
stable under spin commutators generates the same commutators on
that algebra. The residual spin commutes with the algebra.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.ThermalCurrent

namespace Kpz.Yangian

variable {N : ℕ} {G : LieAlg N} {α : Type*} [Fintype α] [DecidableEq α]
    {A : Rep G α} {B : Submodule ℂ (Matrix α α ℂ)}
    {P : Module.End ℂ (Matrix α α ℂ)}

/-- Projecting a generator onto an invariant matrix algebra leaves its
commutator action on that algebra unchanged. -/
lemma TraceProjection.residual (p : TraceProjection B P) (hs : SelfAdjointSpace B)
    (hm : ∀ {X Y}, X ∈ B → Y ∈ B → X*Y ∈ B) {S : Matrix α α ℂ}
    (ha : ∀ X ∈ B, adM S X ∈ B) {X : Matrix α α ℂ} (hx : X ∈ B) :
    Commute (S - P S) X := by
  have he := p.fix hs (ha X hx)
  have hl : ∀ Y ∈ B, X*Y ∈ B := fun _ hy => hm hx hy
  have hr : ∀ Y ∈ B, Y*X ∈ B := fun _ hy => hm hy hx
  rw [ad_apply,map_sub,p.right hs hl hr,p.left hs hl hr] at he
  show (_ - _) * X = X * (_ - _)
  rw [sub_mul,mul_sub]
  linear_combination (norm := abel) -he

/-- The trace projection preserves any commutator action leaving the
subspace invariant, including actions of reducible representations. -/
lemma TraceProjection.commutator (p : TraceProjection B P) (hs : SelfAdjointSpace B)
    {S : Matrix α α ℂ} (ha : ∀ X ∈ B, adM S X ∈ B) (X : Matrix α α ℂ) :
    P (adM S X) = adM S (P X) := by
  apply hs.ext (p.mem _) (ha _ (p.mem _))
  intro Y hy
  have ht := p.pair X _ (ha Y hy)
  rw [p.pair _ _ hy,ad_apply,ad_apply,sub_mul,sub_mul,trace_sub,trace_sub]
  rw [ad_apply,mul_sub,mul_sub,trace_sub,trace_sub] at ht
  simp only [Matrix.mul_assoc] at ht ⊢
  rw [trace_mul_comm S,trace_mul_comm S]
  simp only [Matrix.mul_assoc]
  linear_combination ht

structure SpinAlgebra (A : Rep G α) (B : Submodule ℂ (Matrix α α ℂ)) : Prop where
  one : 1 ∈ B
  mul : ∀ {X Y}, X ∈ B → Y ∈ B → X*Y ∈ B
  star : SelfAdjointSpace B
  stable : ∀ i X, X ∈ B → adM (A.T i) X ∈ B

namespace SpinAlgebra

variable (h : SpinAlgebra A B) (p : TraceProjection B P)

include h p

lemma left {X : Matrix α α ℂ} (hx : X ∈ B) (Y : Matrix α α ℂ) :
    P (X*Y) = X * P Y :=
  p.left h.star (fun _ hy => h.mul hx hy) (fun _ hy => h.mul hy hx) Y

lemma right {X : Matrix α α ℂ} (hx : X ∈ B) (Y : Matrix α α ℂ) :
    P (Y*X) = P Y * X :=
  p.right h.star (fun _ hy => h.mul hx hy) (fun _ hy => h.mul hy hx) Y

lemma residual (i : Fin N) {X : Matrix α α ℂ} (hx : X ∈ B) :
    Commute (A.T i - P (A.T i)) X := by
  exact p.residual h.star h.mul (h.stable i) hx

lemma trace (X : Matrix α α ℂ) : ntr (P X) = ntr X := by
  have he := p.pair X 1 h.one
  rw [mul_one,mul_one] at he
  rw [ntr,ntr,he]

lemma central [Nonempty α] (Y : Matrix α α ℂ) (hy : ∀ X ∈ B, Commute Y X) :
    P Y = ntr Y • 1 := by
  have hc (X) (hx : X ∈ B) : Commute (P Y) X := by
    change P Y * X = X * P Y
    rw [← h.right p hx,← h.left p hx,(hy _ hx).eq]
  have ht (i) : P Y * A.T i = A.T i * P Y := by
    have he := (h.residual p i (p.mem Y)).symm.eq
    rw [mul_sub,sub_mul,(hc _ (p.mem _)).eq] at he
    exact sub_left_inj.mp he
  obtain ⟨z,hz⟩ := A.irred _ ht
  rw [← h.trace p Y,hz,ntr_smul,ntr_one,mul_one]

lemma covariant : Covariant A P := by
  intro i
  apply LinearMap.ext
  intro X
  change P (adM (A.T i) X) = adM (A.T i) (P X)
  exact p.commutator h.star (h.stable i) X

end SpinAlgebra
end Kpz.Yangian
