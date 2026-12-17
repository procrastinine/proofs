import Kpz.ModeExclusion.BrownianGrid

/-!
# Unit-time inputs to the sum test

For bounded observation intervals use joint absolute continuity.
It involves only the indicated compact interval. Path values outside
it can be filled in by independent Brownian increments. For a remote
interval use a variational transition with the input noise split off
on the reference interval.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion

open scoped ENNReal NNReal RealInnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ}
variable {r : ℝ≥0}


open Growth

def CompactLaw (k : Kernel) : Prop :=
  ∀ R : ℝ, 0 < R →
    ∃ (U V : Type) (_ : MeasurableSpace U) (_ : MeasurableSpace V)
      (P : Measure U) (Q : Measure V) (ν : Measure (U × V))
      (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure Q) (_ : IsProbabilityMeasure ν)
      (F : U → ℝ → ℝ) (B : V → ℝ → ℝ),
        MeasurePreserving Prod.fst ν P ∧ MeasurePreserving Prod.snd ν Q ∧ ν ≪ P.prod Q ∧
        BrownianGrid P F ∧ BrownianGrid Q B ∧
        Realizes k ν (F ∘ Prod.fst) (B ∘ Prod.snd) (Set.Icc (-R) R) (Set.Icc (-R) R)

structure UnitSheet {U V : Type} [MeasurableSpace U] [MeasurableSpace V]
    (P : Measure U) (Q : Measure V) (k : Kernel) (v : ℝ≥0) (x r C : ℝ) where
  initial : U × V → ℝ → ℝ
  landscape : U → ℝ → ℝ → ℝ
  height : U × V → ℝ → ℝ
  noise : V → ℝ → ℝ
  input : BrownianGrid Q noise
  output : BrownianGrid (P.prod Q) height
  observes : Realizes k (P.prod Q) height (noise ∘ Prod.snd) (Set.Icc x (x+r)) (Set.Icc 0 r)
  inside : ∀ u i y, y ∈ Set.Icc 0 r → initial (u,i) y - initial (u,i) 0 = noise i y - noise i 0
  outside : ∀ u i j, ∃ b c,
    (∀ y ≤ 0, initial (u,j) y = initial (u,i) y + b) ∧
    (∀ y ≥ r, initial (u,j) y = initial (u,i) y + c)
  formula : ∀ᵐ ω ∂P.prod Q,
    Transition (initial ω) (landscape ω.1) (height ω) x r ∧ Quadrangle (landscape ω.1)
  brownian : BrownianControl (P.prod Q)
    (fun ω s => initial ω (nearest x r+s) - initial ω (nearest x r)) v C
  airy : UnitControl (P.prod Q)
    (fun ω s => landscape ω.1 (nearest x r+s) (nearest x r) + s^2) C

/-- Unit-time data on the remote pairs of intervals of width between
one and two. The law and the splitting can depend on both intervals.
The moment constant and the initial variance are common. -/
structure UnitLaw (k : Kernel) : Prop where
  compact : CompactLaw k
  sheet : ∃ (v : ℝ≥0) (C : ℝ), 0 ≤ C ∧ ∀ x r : ℝ, 1 ≤ r → r ≤ 2 → 2*r ≤ |x| →
    ∃ (U V : Type) (_ : MeasurableSpace U) (_ : MeasurableSpace V)
      (P : Measure U) (Q : Measure V) (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure Q),
        Nonempty (UnitSheet P Q k v x r C)

variable {k : Kernel} {v : ℝ≥0} {C x δ : ℝ} {p : ℕ}

theorem UnitSheet.remote {U V : Type} [MeasurableSpace U] [MeasurableSpace V]
    {P : Measure U} {Q : Measure V} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {j : ℤ} (D : UnitSheet P Q k v x (p*δ) C) (hd : 0 < δ)
    (hr : 1 ≤ p*δ) (hx : |x-p*δ*j| ≤ p*δ) :
    RemotePair p j v C (blockAverage k p δ x) := by
  let E : GroupSheet P Q p v x (p*δ) C := {
    initial := D.initial
    landscape := D.landscape
    height := D.height
    sample := mesh D.height p x δ
    source := mesh D.noise p 0 δ
    input := D.input.standard _ _ _ hd
    output := D.output.standard _ _ _ hd
    increments := fun i =>
      ⟨⟨_,(mesh_inside (x:=x) hd i).2⟩,⟨_,(mesh_inside (x:=x) hd i).1⟩,
        (Real.sqrt (2*δ))⁻¹,fun _ => rfl⟩
    outside := D.outside
    formula := D.formula
    brownian := D.brownian
    airy := D.airy }
  refine ⟨U,V,inferInstance,inferInstance,P,Q,inferInstance,inferInstance,x,p*δ,E,hr,hx,?_⟩
  have he := D.observes.block (x:=x) (p:=p) hd (Set.Subset.rfl) (Set.Subset.rfl)
    (fun i => Normal.square_lp ((D.output.standard _ _ _ hd).normal i))
    (D.input.square_lift measurePreserving_snd 0 hd)
  rw [variation_comp] at he
  exact he.symm

theorem CompactLaw.groups (h : CompactLaw k) {p : ℕ → ℕ} {δ x : ℕ → ℝ}
    (hd : ∀ n, 0 < δ n) {R : ℝ} (hr : 0 < R)
    (hb : ∀ᶠ n in atTop, |x n| + p n*δ n ≤ R) :
    CompactGroups p (fun n => blockAverage k (p n) (δ n) (x n)) := by
  obtain ⟨U,V,mU,mV,P,Q,ν,a,b,c,F,B,hf,hs,ha,hF,hB,he⟩ := h R hr
  refine ⟨U,V,mU,mV,P,Q,ν,a,b,c,
    (fun n => mesh F (p n) (x n) (δ n)),(fun n => mesh B (p n) 0 (δ n)),
    hf,hs,ha,(fun n => hF.standard _ _ _ (hd n)),(fun n => hB.standard _ _ _ (hd n)),
    (fun n m i j => hF.normal _ _ _ _ (hd n) (hd m)),
    (fun n m i j => hB.normal _ _ _ _ (hd n) (hd m)),?_⟩
  filter_upwards [hb] with n hn
  have hp : 0 ≤ (p n:ℝ)*δ n := mul_nonneg (by positivity) (hd n).le
  have h₁ : Set.Icc (x n) (x n+p n*δ n) ⊆ Set.Icc (-R) R :=
    Set.Icc_subset_Icc (by linarith [neg_le_abs (x n)]) (by linarith [le_abs_self (x n)])
  have h₂ : Set.Icc (0:ℝ) (p n*δ n) ⊆ Set.Icc (-R) R :=
    Set.Icc_subset_Icc (by linarith) (by linarith [abs_nonneg (x n)])
  have h' := he.block (hd n) h₁ h₂ (hF.square_lift hf _ (hd n)) (hB.square_lift hs _ (hd n))
  rw [variation_comp,variation_comp] at h'
  exact h'.symm

end Kpz.ModeExclusion
