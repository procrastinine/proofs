import Kpz.Profile.WaveUniformGridPoint
import Kpz.Profile.WaveUniformGridOrder
import Kpz.Profile.WaveUniformLattice

/-!
# A common grid for the finite matrix cuts

Each query of a vertex is evaluated in an ordering of the same
initial array. Along an increasing rectangle the variances are
therefore additive. The estimate on opposite corners only uses
the single-cell prices and the individual edge variances.
-/

noncomputable section

open Matrix Real MeasureTheory Kpz.Profile.Scatter
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

open Square.Rotation Groups

variable {n : ℕ} [NeZero n] {ι : Type} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {p : Ω → ι → Line n} {U V : Ω → RotationGroup n}
  {L : List ι} {i : ι} {R : ℝ} {s : ι → RowLabel}

variable [IsProbabilityMeasure μ] (hs : ∀ i, Small R (s i))
  (hi : Function.Injective fun i => (s i).v) (w : ℂ) (j : Fin n)

lemma point_potential (h : Draw μ p U V) (hr : 0 < R) (hw : ‖w‖ ≤ 1)
    (A B : ℕ → List ι) {a b k l : ℕ} (hd : (corner A B k l).Nodup)
    (ha : a ≤ k) (hb : b ≤ l) :
    ‖h.point hs hi w j (corner A B k l) - h.point hs hi w j (corner A B a b)‖^2 =
      logVariance hs w j (corner A B k l) - logVariance hs w j (corner A B a b) := by
  obtain ⟨C,hC⟩ := corner_tail A B ha hb
  rw [h.point_perm hs hi w j hr hw hd hC,logVariance_perm hs w j hC,
    h.comparable hs hi w j hr hw C _ (hC.nodup hd),logVariance_append,add_sub_cancel_right]

theorem point_lattice (h : Draw μ p U V) (hr : 0 < R) (hw : ‖w‖ ≤ 1)
    (hn : 1 < n) (A B : ℕ → List ι) {k : ℕ} (hd : (corner A B k k).Nodup)
    {H C c q : ℝ}
    (ha : ∀ i < k, logVariance hs w j (A i) ≤ C ∧ moveSum hs w (A i)/n ≤ H)
    (hb : ∀ i < k, logVariance hs w j (B i) ≤ C ∧ moveSum hs w (B i)/n ≤ H)
    (hc : ∀ a < k, ∀ b < k, ∀ D : Rectangle n s (A a) (B b),
      3*(pathCost hs w c n H (A a) + pathCost hs w c n H (B b) + c^2 * (((n:ℝ)-1)/n^2 *
        (duration n s (A a) + duration n s (B b) - 2*D.covariance))) ≤ C*q^2) :
    Segment.Lattice (fun a b => h.point hs hi w j (corner A B a b)) k C q := by
  constructor
  · exact ⟨fun a b => logVariance hs w j (corner A B a b),
      fun _ _ _ _ hu hv hx hy => point_potential hs hi w j h hr hw A B
        (corner_nodup A B hd hx hy) hu hv⟩
  · intro a b l hx hy
    rw [point_potential hs hi w j h hr hw A B (corner_nodup A B hd hx hy)
      (Nat.le_add_right _ _) (Nat.le_add_right _ _)]
    exact corner_span hs w j A B (fun _ e => (ha _ e).1) (fun _ e => (hb _ e).1) a b l hx hy
  intro a b hx hy
  have hn₁ := corner_nodup A B hd (Nat.le_of_lt hx) hy
  have hn₂ := (corner_next A B a b).nodup (corner_nodup A B hd hx hy)
  have hn₃ := hn₂.of_append_left
  have hv : ∀ i ∈ A a, ∀ r ∈ B b, (s i).v ≠ (s r).v :=
    fun i hu r hv he => (List.nodup_append.mp hn₃).2.2 i hu r hv (hi he)
  obtain ⟨D⟩ := Rectangle.exists_of_separated n hn₃ hv
  rw [corner_left,h.point_perm hs hi w j hr hw hn₁ (corner_right A B a b)]
  exact (h.across hs hi w j hr hw hn D hn₂ c (ha a hx).2 (hb b hy).2).trans (hc a hx b hy D)

theorem point_length (h : Draw μ p U V) (hr : 0 < R) (hw : ‖w‖ ≤ 1)
    (hn : 1 < n) (A B : ℕ → List ι) {k m : ℕ} (hd : (corner A B k k).Nodup)
    {H C c q : ℝ}
    (ha : ∀ i < k, logVariance hs w j (A i) ≤ C ∧ moveSum hs w (A i)/n ≤ H)
    (hb : ∀ i < k, logVariance hs w j (B i) ≤ C ∧ moveSum hs w (B i)/n ≤ H)
    (hc : ∀ a < k, ∀ b < k, ∀ D : Rectangle n s (A a) (B b),
      3*(pathCost hs w c n H (A a) + pathCost hs w c n H (B b) + c^2 * (((n:ℝ)-1)/n^2 *
        (duration n s (A a) + duration n s (B b) - 2*D.covariance))) ≤ C*q^2)
    (hC : 0 ≤ C) (hq : 0 ≤ q) (hm : m+⌊m*q⌋₊+1 ≤ k) :
    ‖h.point hs hi w j (steps A m) - h.point hs hi w j (steps B m)‖^2 ≤ C*m*(16*q) := by
  have he := (point_lattice hs hi w j h hr hw hn A B hd ha hb hc).length hC hq hm
  simpa only [corner,steps,List.append_nil,List.nil_append] using he

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
