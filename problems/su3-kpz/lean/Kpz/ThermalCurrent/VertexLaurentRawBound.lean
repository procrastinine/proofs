import Kpz.ThermalCurrent.VertexLaurentPowers

/-!
# A uniform tracial bound at every stage of the descending average

For any prescribed number of scales and any positive Casimir, a
single rapidity slope works for all tests in that eigenspace. Omitted
levels, repetitions inside blocks and arbitrary spectators are allowed.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.Profile Kpz.ThermalRegister

namespace Laurent

variable {β γ δ : Type} [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {t k : ℕ}

open Kpz.Yangian.Mixed
open PowerSeries (coeff)

open ShortRoot

open Kpz.Lax Kpz.Profile.Cut Kpz.Rows.Finite

variable {m n : ℕ}

open Kpz.ThermalTransport.Auxiliary

variable {T : Ladder V h} {Q : RationalSquare V} {u : ℝ}
    {A B D : List (Slot T α)} {i j r : Slot T α}

variable [NeZero d]


open Powers Filter
open scoped Topology

variable {L : List (List (Slot T α))} {r a M : ℕ} {W : Network T}
    {X : Mat (Cfg d m)} {C q χ : ℝ}

lemma Schedule.energy [Nonempty α] (h : Schedule (spacing a r) (copies a r) L)
    (hr : 1 < r) (hM : M ≤ r) (hl : L.length ≤ M)
    (hd : W.ReadBound X (precision a M) C q) (hC : 0 ≤ C) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (he : (r:ℝ)^precision a M * q^r ≤ 1) :
    normalizedHS (W.raw X L)^2 * (r:ℝ)^(2*a*L.length) ≤
      (normalizedHS X^2 + 2*(normalizedHS X*C)) * 4^L.length := by
  have hX := normalizedHS_nonneg X
  induction L using List.reverseRecOn with
  | nil =>
    have hx : normalizedHS (W.raw X ([] : List (List (Slot T α)))) = normalizedHS X :=
      normalizedHS_hom (siteStar _ _) _
    rw [hx,List.length_nil,mul_zero,pow_zero,pow_zero,mul_one,mul_one]
    exact le_add_of_nonneg_right (by positivity)
  | append_singleton L B ih =>
    rw [List.length_append,List.length_singleton] at hl ⊢
    have h₁ : 1 ≤ (r:ℝ) := by exact_mod_cast hr.le
    have h₂ := h.lag (spacing_gt a hr) (copies_pos a hr) hd hC hq hq'
      (by positivity) (inv_le_one_of_one_le₀ h₁)
      (mass_budget a hr (show L.length ≤ r by omega)) r
    rw [←mul_assoc (normalizedHS X) C] at h₂
    exact step hr (sq_nonneg _) (by positivity) (le_add_of_nonneg_left (sq_nonneg _))
      he hq hl (ih h.last.1 (by omega)) h₂

namespace Network

def RawEstimate (W : Network T) (a M : ℕ) (X : Mat (Cfg d m)) (C : ℝ) :=
  ∀ᶠ r : ℕ in atTop, ∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (L : List (List (Slot T α))), Schedule (spacing a r) (copies a r) L →
      L.length ≤ M → normalizedHS (W.raw X L) ≤ C / (r:ℝ)^(a*L.length)

lemma ReadBound.raw (hd : W.ReadBound X (precision a M) C q)
    (hC : 0 ≤ C) (hq : 0 ≤ q) (hq' : q < 1) :
    ∃ D : ℝ, 0 < D ∧ W.RawEstimate a M X D := by
  let D := normalizedHS X^2 + 2*(normalizedHS X*C)
  have hX := normalizedHS_nonneg X
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨Real.sqrt (D * 4^M) + 1,by positivity,?_⟩
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one (precision a M) hq hq'
  filter_upwards [eventually_gt_atTop 1,eventually_ge_atTop M,
    ht.eventually (ge_mem_nhds zero_lt_one)] with r hr hm he
  intro α _ _ _ L h hl
  rw [le_div_iff₀ (by positivity)]
  apply le_trans _ (le_add_of_nonneg_right zero_le_one)
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,←pow_mul,show a*L.length*2 = 2*a*L.length by ring]
  exact (h.energy hr hm hl hd hC hq hq'.le he).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hl) hD)

lemma choose (T : Ladder V h) (Q : RationalSquare V) (P : ℝ → Prop)
    (hP : ∀ᶠ u : ℝ in atTop, P u) :
    ∃ W : Network T, W.square = Q ∧ P W.u := by
  obtain ⟨r,hr⟩ := eventually_atTop.1 hP
  let F : ℝ → Prop := fun u => ∀ i j k, i < j → j < k →
    let M := Mixed.firstTwo _ _ (T.Carrier k) (single T Q u i j)
    let U := Mixed.left _ (T.Carrier j) _ (single T Q u i k)
    let L := Mixed.right (T.Carrier i) _ _ (single T Q u j k)
    Phase (M*U*L) (L*U*M)
  have hc : ∀ᶠ u : ℝ in cocountable, F u := Laurent.braid T Q
  have he : ∃ u ≥ r, F u := by
    by_contra! he
    have hm : (Set.Icc r (r+1)).Countable :=
      (mem_cocountable.mp hc).mono fun u hu => he u hu.1
    have := Cardinal.Real.Icc_countable_iff.mp hm
    linarith
  obtain ⟨u,hu,hf⟩ := he
  exact ⟨⟨Q,u,hf⟩,rfl,hr u hu⟩

/-- A single slope, which may be required to meet further eventual
conditions, gives the estimates on every admissible register list. -/
theorem raw_bound (T : Ladder V h) (Q : RationalSquare V)
    (hN : 0 < N)
    (hχ : 0 < χ) (m a M : ℕ) {P : ℝ → Prop} (hP : ∀ᶠ u : ℝ in atTop, P u) :
    ∃ W : Network T, W.square = Q ∧ P W.u ∧
      ∀ X : Mat (Cfg d m), physicalLap (generators V m) X = (χ:ℂ) • X →
        ∃ C : ℝ, 0 < C ∧ W.RawEstimate a M X C := by
  have hp : 0 < precision a M := Nat.succ_pos _
  obtain ⟨W,hW,hu,C,q,hC,hq,hq',hd⟩ :=
    choose T Q _ (hP.and (read_bound T Q hN hχ hp m))
  refine ⟨W,hW,hu,?_⟩
  intro X hX
  exact (hd W hW rfl X hX).raw
    (mul_nonneg (by unfold coeffCost; positivity) hC.le) hq.le hq'

end Network
end Laurent
end Kpz.ThermalCurrent
