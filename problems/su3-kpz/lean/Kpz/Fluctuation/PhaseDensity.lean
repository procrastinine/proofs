import Kpz.Fluctuation.LinearProbe

/-!
# Density of functions of the initial linear field

The exponentials of linear probes span a dense subspace. This
identifies all square-integrable observables on the spectrum as
functions of the initial field up to null sets.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]


open Kpz.Profile Kpz.Profile.Scatter

open Kpz.Setting Kpz.Experiment Filter Topology
open Kpz.Singlet (expI)
open scoped InnerProductSpace

variable {k n : ℕ} {L R : ℕ → ℕ}

open Kpz.Transport Kpz.Fibre Kpz.Profile.Cut Kpz.ZeroMomentum

variable {q : Mat (Fin d)} {b : ℕ → ℤ} {t : ℝ} {X Y : ℕ → Hs d}

open UniformSpace

open Kpz.ModeExclusion.Quantum

variable {Z : ℕ → Hs d} {F : Window d L}

variable {A B : Operator d}

open MeasureTheory WeakDual
open scoped IsMulCommutative ENNReal CompactlySupported

variable {V : Space d ≃ₗᵢ[ℂ] Space d}

variable {M : ℕ → ℕ} (hb : Located b) (hL : Sized L)

def IsPhase (x v : Space d) := LinearProbe v ∧ ⇑(random d x) =ᵐ[fieldLaw d] phase v

lemma phase_word (l : List (Pulse d L)) :
    IsPhase (realize d (basicTest hb hL (Pulse.basic_product l))) (Pulse.sumField hb l) :=
  ⟨⟨_,_,hb,hL,l,rfl⟩,(random_test_ae _).trans (Pulse.phase_sum hb hL l).symm⟩

theorem LinearProbe.phase_exists {v : Space d} (h : LinearProbe v) : ∃ x, IsPhase x v := by
  obtain ⟨b,L,hb,hL,l,rfl⟩ := h
  exact ⟨_,phase_word hb hL l⟩

omit [NeZero d] in
lemma WavePolynomial.basic (hf : WavePolynomial F) : Basic F := by
  induction hf with
  | word l => exact Pulse.basic_product l
  | add _ _ hu hv => exact hu.add hv
  | smul c _ h => exact h.smul c

lemma basicTest_add {G : Window d L} (hF : Basic F) (hG : Basic G) :
    basicTest hb hL (hF.add hG) = basicTest hb hL hF + basicTest hb hL hG := by
  apply Subtype.ext
  funext N
  exact emb_add _ _ _

lemma basicTest_smul (hF : Basic F) (c : ℂ) :
    basicTest hb hL (hF.smul c) = c • basicTest hb hL hF := by
  apply Subtype.ext
  funext N
  exact emb_smul _ _ _

theorem phase_induction {P : Space d → Prop} (hc : IsClosed {v | P v})
    (hw : ∀ x v, IsPhase x v → P x) (ha : ∀ x y, P x → P y → P (x+y))
    (hs : ∀ (c : ℂ) x, P x → P (c • x)) (x : Space d) : P x := by
  refine DenseRange.induction_on (realize_dense d) x hc fun y => ?_
  obtain ⟨b,L,F,hb,hL,hF,he⟩ := istest y
  have hy : y = basicTest hb hL hF := Subtype.ext (funext he).symm
  rw [hy]
  clear hy he y
  have hf := hF.expand
  change P (realize d (basicTest hb hL hf.basic))
  clear hF
  induction hf with
  | word l => exact hw _ _ (phase_word hb hL l)
  | @add F G hF hG i j =>
    rw [show basicTest hb hL (hF.add hG).basic =
        basicTest hb hL hF.basic + basicTest hb hL hG.basic from basicTest_add _ _ _ _,map_add]
    exact ha _ _ i j
  | @smul F c hF i =>
    rw [show basicTest hb hL (hF.smul c).basic = c • basicTest hb hL hF.basic from
      basicTest_smul _ _ _ _,map_smul]
    exact hs _ _ i

theorem phase_total {x y : Space d} (he : ∀ z v, IsPhase z v → ⟪z,x⟫_ℂ = ⟪z,y⟫_ℂ) :
    x = y := by
  apply ext_inner_left ℂ
  refine phase_induction (P:=fun z => ⟪z,x⟫_ℂ = ⟪z,y⟫_ℂ)
    (isClosed_eq (by fun_prop) (by fun_prop)) he ?_ ?_
  · intro z w hz hw
    rw [inner_add_left,inner_add_left,hz,hw]
  · intro c z hz
    rw [inner_smul_left,inner_smul_left,hz]

end Kpz.Fluctuation
