import Kpz.Profile.ScatterGaugeTable

/-!
# A finite spectral test for a travelling packet

Three real quadratic forms in a table of row-product distances suffice.
Two recover the sine and cosine tests. The third measures the average
charge transfer between the observations and controls the derivative
errors.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Matrix MeasureTheory ProbabilityTheory Kpz.LaxFamily
open scoped ComplexConjugate ProbabilityTheory Matrix.Norms.L2Operator
namespace Kpz.Profile.Gauge
open Scatter Cut

variable {n d : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Fin n → Kernel ℝ Ω} [∀ i, IsMarkovKernel (κ i)]
  {ι α β γ : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β] [Fintype γ]
  {l : ι → RowLabel} {L M : List ι} {N R K U : ℝ}
  {V T : (ι → Plane (Fin d)) → ι → Plane (Fin d)}

variable (A : Observation α l R K L) (B : Observation β l R K M)
  (C : Cuts γ L M)

structure Tests (d : ℕ) [NeZero d] (A : Observation α l R K L)
    (B : Observation β l R K M) (C : Cuts γ L M) where
  f : γ → ℝ
  f' : γ → ℝ
  g : γ → ℝ
  g' : γ → ℝ
  r : γ → ℝ
  left : C.Test A A.cosine f d
  left' : C.Test A A.sine f' d
  right : C.FinalTest B B.cosine g d
  right' : C.FinalTest B B.sine g' d
  rotate : C.Rotation A B r d

namespace Tests

variable {A B C} (W : Tests d A B C)
  (D : ∀ i, JointRows hS (S.V.T i) (probe S i) (κ i))
  (a : ι → Fin (d-1))

/-- A uniform bound at the tested value of the change of origin. -/
structure Check (D : ∀ i, JointRows hS (S.V.T i) (probe S i) (κ i))
    (a : ι → Fin (d-1)) (W : Tests d A B C) (s x ε : ℝ) where
  N : ℝ
  U : ℝ
  geometry : Geometry (fun i => moved (l i) s) U N
  cos : ℝ
  sin : ℝ
  target : cos + sin = x
  variance : ℝ
  bound : 2*S.V.cT*(n*variance) ≤ K
  cosine : ∀ k, |polarized W.f W.g
    (C.factorTable a (fun i => moved (l i) s) N (D k)) - cos| +
    C.expense W.f W.g (probe S k) U N ≤ ε/2
  sine : ∀ k, |polarized W.f' W.g'
    (C.factorTable a (fun i => moved (l i) s) N (D k)) - sin| +
    C.expense W.f' W.g' (probe S k) U N ≤ ε/2
  rotation : ∀ k, polarized W.r W.r
    (C.factorTable a (fun i => moved (l i) s) N (D k)) +
    C.expense W.r W.r (probe S k) U N ≤ variance

variable {D a W} {x s ε : ℝ}

theorem Check.estimates (c : Check D a W s x ε) (ht : Reorders l L M T) :
    let ν := planeLaws d (Cell.height ∘ a)
    rotationError A B ν T s ≤ K ∧
    |signal A B ν T (averageTrace S) s - x| ≤ ε := by
  intro ν
  have hs := c.geometry.separated A.cut.nodup
  obtain ⟨V,hV,hc,_⟩ := permute_exists ν
    (planeLaws_invariant d (Cell.height ∘ a)) ht.perm hs
  let F := C.entry hV
  constructor
  · rw [Cuts.rotation_observed C A B ht hV hc hs _ W.rotate]
    exact (View.rotation_estimate F D a c.geometry A.cut.nodup W.rotate.centered
      c.rotation).trans c.bound
  rw [signal,Cuts.correlation_observed C A B ht hV hc hs _ W.left W.right,
    Cuts.correlation_observed C A B ht hV hc hs _ W.left' W.right',
    ← c.target,add_sub_add_comm]
  refine (abs_add_le _ _).trans ?_
  have h₁ := View.correlation_estimate F F D a c.geometry A.cut.nodup
    W.left.centered W.right.centered c.cosine
  have h₂ := View.correlation_estimate F F D a c.geometry A.cut.nodup
    W.left'.centered W.right'.centered c.sine
  exact (add_le_add h₁ h₂).trans_eq (by ring)

open Set

theorem certified [Nonempty α] [Nonempty β] (hp : L.Perm M) (hs : Separated l L)
    {H : ℝ → ℝ} (hc : ∀ s ∈ Icc (0:ℝ) 1, Nonempty (Check D a W s (H s) ε)) :
    ∃ f : ℝ → ℝ, FromSlices (averageTrace S) R K f ∧
      ∀ s ∈ Icc (0:ℝ) 1, |f s - H s| ≤ ε := by
  let ν := planeLaws d (Cell.height ∘ a)
  have hν := planeLaws_invariant d (Cell.height ∘ a)
  obtain ⟨T,ht,hT,hm,_⟩ := permute_exists ν hν hp hs
  refine ⟨signal A B ν T (averageTrace S),
    signal_from_slices A B hν hm hT _ ?_,?_⟩
  · intro s hs
    exact ((hc s hs).some.estimates ht).1
  intro s hs
  exact ((hc s hs).some.estimates ht).2

end Tests
end Kpz.Profile.Gauge
