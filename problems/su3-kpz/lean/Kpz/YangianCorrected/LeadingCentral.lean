import Kpz.YangianCorrected.ExchangePencil

/-!
# Centrality at the first possible discrepancy of two passages

The next coefficient expresses a physical commutator as a commutator with
the leading auxiliary action. These two spaces are orthogonal for the
Hilbert–Schmidt product, even when the physical representation is reducible.
-/

noncomputable section
open Matrix Finset PowerSeries Kpz.Yangian
namespace Kpz.Yangian.Corrected.Fundamental.Braid

attribute [local instance 100] LieRing.ofAssociativeRing
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open scoped ComplexOrder
variable {q p r j : Triple (Mat ι)} {u v : ℂ}


def mixed (q p r : Triple (Mat ι)) := twist q p + twist q r + twist p r

structure Distinct (q p j : Triple (Mat ι)) (u v : ℂ) : Prop where
  spin₁ : Spin q
  spin₂ : Spin p
  herm₁ : ∀ i, star (q i) = q (opp i)
  herm₂ : ∀ i, star (p i) = p (opp i)
  apart : Apart q p
  apart₁ : Apart q j
  apart₂ : Apart p j
  nz₁ : u ≠ 0
  nz₂ : v ≠ 0
  diff : u ≠ v

def Central (q p r j : Triple (Mat ι)) (D : Mat ι) : Prop :=
  (∀ i, Commute D (q i)) ∧ (∀ i, Commute D (p i)) ∧
  (∀ i, Commute D (r i)) ∧ (∀ i, Commute D (j i))

variable {P Q : PowerSeries (Mat ι)} {V : Triple (Mat ι)}

lemma Distinct.orthogonal (h : Distinct q p j u v) {D : Mat ι}
    (hs : ∀ i, Commute D (q i)) (ht : ∀ i, Commute D (p i))
    (a : Axis) (E : Mat ι)
    (he : rate q p u v a * E - E * rate q p u v a = D * j a - j a * D) :
    Commute D (j a) := by
  apply sub_eq_zero.mp
  rw [← he]
  apply ad_null
  rw [he]
  change Commute (star (D*j a - j a*D)) (u • q a + v • p a)
  apply Commute.star_left
  rw [star_add,star_smul,star_smul,h.herm₁,h.herm₂]
  have e (x : Triple (Mat ι)) (hx : ∀ i, Commute D (x i)) (hj : Apart x j) :
      Commute (D * j a - j a * D) (x (opp a)) := by
    have h₁ : Commute (j a) (x (opp a)) := hj.symm.mul _ _
    exact ((hx _).mul_left h₁).sub_left (h₁.mul_left (hx _))
  exact ((e _ hs h.apart₁).smul_right _).add_right ((e _ ht h.apart₂).smul_right _)

lemma Distinct.central (h : Distinct q p j u v)
    (hp : Sends (q+p+r) (rate q p u v) (j+mixed q p r) V P)
    (hq : Sends (q+p+r) (rate q p u v) (j+mixed q p r) V Q)
    {n : ℕ} (hz : ∀ i < n, coeff i (P-Q) = 0) :
    Central q p r j (coeff n (P-Q)) := by
  let D := coeff n (P-Q)
  have hl (i : Axis) : Commute D (rate q p u v i) :=
    pencil_initial (hp.difference hq i) hz
  obtain ⟨hs,ht⟩ := separate_rates h.spin₁ h.spin₂ h.apart h.nz₁ h.nz₂ h.diff hl
  have hr (i : Axis) : Commute D (r i) := by
    have hu := stable_coeff (T:=q+p+r)
      (P:=P-Q) (fun a => (hp.stable a).sub_right (hq.stable a)) n i
    simpa only [Pi.add_apply,add_sub_cancel_left] using
      hu.sub_right ((hs i).add_right (ht i))
  refine ⟨hs,ht,hr,fun i => ?_⟩
  have hm : Commute D (mixed q p r i) :=
    ((commutes_twists hs ht i).add_right (commutes_twists hs hr i)).add_right
      (commutes_twists ht hr i)
  have he := pencil_next (hp.difference hq i) (hq.swap i) hq.unit hz
  rw [Pi.add_apply,mul_add,add_mul,hm.eq,add_sub_add_right_eq_sub] at he
  exact h.orthogonal hs ht i _ he

lemma Distinct.dual (h : Distinct q p j u v) (hc : Compact r j)
    {D : Mat ι} (hd : Central q p r j D) : Central q p r j Dᴴ := by
  refine ⟨fun i => Commute.star_left ?_,fun i => Commute.star_left ?_,
    fun i => Commute.star_left ?_,fun i => Commute.star_left ?_⟩
  · rw [h.herm₁]; exact hd.1 _
  · rw [h.herm₂]; exact hd.2.1 _
  · rw [hc.zero]; exact hd.2.2.1 _
  · rw [hc.one]; exact (hd.2.2.2 _).neg_right

/-- Equality of the two exchanges is forced without assuming the physical
spin representation is irreducible. -/
theorem Distinct.equality (h : Distinct q p j u v) (hc : Compact r j)
    {R : PowerSeries (Mat ι)}
    (hp : Sends (q+p+r) (rate q p u v) (j+mixed q p r) V (P*Q*R))
    (hq : Sends (q+p+r) (rate q p u v) (j+mixed q p r) V (R*Q*P))
    (hP : coeff 0 P = 1)
    (hn : ∀ D, Central q p r j D → Commute (C D) P ∧ Commute (C D) R) :
    P*Q*R = R*Q*P := by
  apply sub_eq_zero.mp
  apply PowerSeries.ext
  intro n
  rw [map_zero]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨he,hf⟩ := hn _ (h.dual hc (h.central hp hq ih))
    exact trace_conjTranspose_mul_self_eq_zero_iff.mp (trace_difference hP he hf ih)

end Kpz.Yangian.Corrected.Fundamental.Braid
