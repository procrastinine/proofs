import Kpz.ModeExclusion.VariationAC

/-!
# Protecting all increments of a distant group

We apply the quadrangle inequality to the landscape kernel with
its parabolic term included. Comparison with one fixed start at
the nearest endpoint excludes all wrong-side starts throughout
the group. The bound is independent of the mesh and uses only
least upper bounds.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion

open scoped ENNReal NNReal RealInnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ}
variable {r : ℝ≥0}


namespace Growth

def Quadrangle (K : ℝ → ℝ → ℝ) : Prop :=
  ∀ a b x y, a ≤ b → x ≤ y → K a y + K b x ≤ K a x + K b y

def nearest (x r : ℝ) : ℝ := if 0 ≤ x then x else x+r

def middle (B : ℝ → ℝ) (K : ℝ → ℝ → ℝ) (z R : ℝ) : Prop :=
  ∀ y, R ≤ |y-z| → B y + K y z < B z + K z z

def Transition (B : ℝ → ℝ) (K : ℝ → ℝ → ℝ) (H : ℝ → ℝ) (x r : ℝ) : Prop :=
  ∀ z ∈ Set.Icc x (x+r), IsLUB (Set.range fun y => B y + K y z) (H z)

variable {K : ℝ → ℝ → ℝ} {B B' H H' : ℝ → ℝ} {x y z v R : ℝ}

lemma middle.right (h : middle B K y R) (hk : Quadrangle K) (hy : y ≤ z)
    (hv : v ≤ y) (hd : R ≤ y-v) :
    B v + K v z ≤ B y + K y z := by
  have he := h v ((le_abs.mpr <| Or.inr (by linarith)) : R ≤ |v-y|)
  linarith [hk v y y z hv hy]

lemma middle.left (h : middle B K y R) (hk : Quadrangle K) (hy : z ≤ y)
    (hv : y ≤ v) (hd : R ≤ v-y) :
    B v + K v z ≤ B y + K y z := by
  have he := h v (hd.trans (le_abs_self _))
  linarith [hk y v z y hv hy]

lemma compare_transition {r c : ℝ} {S : Set ℝ} (hy : y ∈ S) (hz : z ∈ Set.Icc x (x+r))
    (hu : Transition B K H x r) (hv : Transition B' K H' x r)
    (he : ∀ a ∈ S, B' a = B a + c)
    (hl : ∀ a ∉ S, B a + K a z ≤ B y + K y z)
    (hl' : ∀ a ∉ S, B' a + K a z ≤ B' y + K y z) :
    H' z = H z + c := by
  have h₁ : IsLUB (Set.range fun a => B a + K a z) (H z) := hu _ hz
  have h₂ : IsLUB (Set.range fun a => B' a + K a z) (H' z) := hv _ hz
  have hb (a) : B a + K a z ≤ H z := h₁.1 ⟨a,rfl⟩
  have hb' (a) : B' a + K a z ≤ H' z := h₂.1 ⟨a,rfl⟩
  refine le_antisymm (h₂.2 ?_) (le_sub_iff_add_le.mp (h₁.2 ?_))
  · rintro _ ⟨a,rfl⟩
    dsimp only
    by_cases ha : a ∈ S
    · linarith only [he _ ha,hb a]
    · linarith only [hl' a ha,he _ hy,hb y]
  · rintro _ ⟨a,rfl⟩
    dsimp only
    by_cases ha : a ∈ S
    · linarith only [he _ ha,hb' a]
    · linarith only [hl a ha,he _ hy,hb' y]

theorem group_transition {r : ℝ} (hx : 2*r ≤ |x|) (hd : 2*R ≤ |x|)
    (hk : Quadrangle K) (hu : Transition B K H x r) (hv : Transition B' K H' x r)
    (he : ∃ b c, (∀ a ≤ 0, B' a = B a + b) ∧ (∀ a ≥ r, B' a = B a + c))
    (hm : middle B K (nearest x r) R) (hn : middle B' K (nearest x r) R) :
    ∃ c, ∀ z ∈ Set.Icc x (x+r), H' z = H z + c := by
  obtain ⟨b,c,hb,hc⟩ := he
  rcases le_or_gt 0 x with hp | hp
  · rw [abs_of_nonneg hp] at hx hd
    rw [nearest,ite_eq_left hp] at hm hn
    refine ⟨c,fun z hz => compare_transition (S:=Set.Ici r) (y:=x) (show r ≤ x by linarith)
      hz hu hv hc ?_ ?_⟩
    · intro a ha
      have ha' : a < r := lt_of_not_ge ha
      exact hm.right hk hz.1 (by linarith) (by linarith)
    · intro a ha
      have ha' : a < r := lt_of_not_ge ha
      exact hn.right hk hz.1 (by linarith) (by linarith)
  · rw [abs_of_neg hp] at hx hd
    rw [nearest,ite_eq_right hp.not_ge] at hm hn
    refine ⟨b,fun z hz => compare_transition (S:=Set.Iic 0) (y:=x+r)
      (show x+r ≤ 0 by linarith) hz hu hv hb ?_ ?_⟩
    · intro a ha
      have ha' : 0 < a := lt_of_not_ge ha
      exact hm.left hk hz.2 (by linarith) (by linarith)
    · intro a ha
      have ha' : 0 < a := lt_of_not_ge ha
      exact hn.left hk hz.2 (by linarith) (by linarith)

lemma local_middle {B : Ω → ℝ → ℝ} {L : Ω → ℝ → ℝ → ℝ} {v : ℝ≥0} {C : ℝ}
    (hc : 0 ≤ C) (hR : 1 ≤ R)
    (hb : BrownianControl μ (fun ω s => B ω (z+s)-B ω z) v C)
    (hs : UnitControl μ (fun ω s => L ω (z+s) z + s^2) C) :
    ∃ E : Set Ω, MeasurableSet E ∧ R^12 * μ.real E ≤ sheetCost v C ∧
      ∀ᵐ ω ∂μ, ω ∉ E → middle (B ω) (L ω) z R := by
  obtain ⟨E,hE,hb',hg⟩ := localize (F:=B) (z:=z) (l:=1) (a:=1) zero_lt_one hc hR
    (by simpa using hb) hs
  refine ⟨E,hE,hb',?_⟩
  filter_upwards [hg] with ω he hω y hy
  simpa only [score,one_mul,add_sub_cancel,add_sub_cancel_right,add_zero]
    using he hω (y-z) hy

end Growth
end Kpz.ModeExclusion
