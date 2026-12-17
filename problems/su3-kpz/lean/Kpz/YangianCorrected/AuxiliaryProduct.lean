import Kpz.YangianCorrected.DoubletPencil

/-!
# Concatenation of auxiliary products

For a product of auxiliary factors written from left to right, the
doubled level-one auxiliary action uses the reverse tensor order.
-/

noncomputable section
open Matrix Finset PowerSeries Kpz.Yangian
namespace Kpz.Yangian.Corrected.Fundamental.Braid

attribute [local instance 100] LieRing.ofAssociativeRing
variable {ι : Type} [Fintype ι] [DecidableEq ι]


variable {A B : Type} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
variable {q p r j k l : Triple A} {u : ℂ} {P Q : PowerSeries A}

abbrev Runs (q k r j : Triple A) (u : ℂ) (P : PowerSeries A) :=
  Sends (q+r) (u • q) (k+j+twist q r) (k+j-twist q r) P

lemma concatenate (hp : Runs q k r j u P) (hq : Runs p l r j u Q)
    (hr : Apart r q) (hb : Stable p P) (hc : Stable l P)
    (hd : Stable q Q) (he : Stable k Q) :
    Runs (q+p) (k+l+twist p q) r j u (P*Q) := by
  have hv := hp.augment hb (hb.scale u) (hc.add (hb.twists hp.stable))
  have hw := hq.augment hd (hd.scale u) (he.add (hq.stable.twists hd))
  rw [twist_add_right] at hv
  rw [twist_add_left,flip_twist hr] at hw
  unfold Runs
  rw [smul_add,twist_add_left]
  refine Sends.join (V:=k+l+twist p q+j-twist q r+twist p r) ?_ ?_
  · convert hv using 1 <;> abel
  · convert hw using 1 <;> abel

lemma empty_line (r j : Triple A) (u : ℂ) :
    Runs 0 0 r j u 1 := by
  have hz : twist (0 : Triple A) r = 0 := by
    funext i
    cases i <;> simp [twist]
  unfold Runs
  rw [hz,add_zero,sub_zero]
  exact ⟨by simp,fun _ => Commute.one_right _,fun _ => by rw [mul_one,one_mul]⟩

lemma retwist (f : A →ₐ[ℂ] B) (q p : Triple A) :
    f ∘ twist q p = twist (f ∘ q) (f ∘ p) := by
  funext i
  cases i <;> simp [twist,two_mul]

lemma map_line (hp : Runs q k r j u P) (f : A →ₐ[ℂ] B) :
    Runs (f ∘ q) (f ∘ k) (f ∘ r) (f ∘ j) u (PowerSeries.map f.toRingHom P) := by
  have ht := hp.map f.toRingHom
  have add (a b : Triple A) : f ∘ (a+b) = f ∘ a + f ∘ b := by ext; simp
  have sub (a b : Triple A) : f ∘ (a-b) = f ∘ a - f ∘ b := by ext; simp
  have sm (a : Triple A) : f ∘ (u • a) = u • (f ∘ a) := by ext; simp
  simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,add,sub,sm,retwist] at ht
  exact ht

theorem doublet_runs {M : ℕ → Block A} (hm : Solution q j M)
    {s : ℕ} (hs : 0 < s) (c : ℂ) :
    Runs T (((-2:ℂ)*c) • T) (lift q) (lift j) (slope s) (substitute s c M) := by
  unfold Runs
  rw [add_assoc,add_sub_assoc]
  exact doublet_sends hm hs c

end Kpz.Yangian.Corrected.Fundamental.Braid

