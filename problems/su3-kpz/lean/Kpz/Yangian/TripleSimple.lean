import Kpz.Yangian.MixedInterchange
import Kpz.Yangian.DoublePencil

/-!
# Generic simplicity from three separate physical rows

We arrange the tests at three centers into a single linear system.
The two far rows depend quadratically on separate parameters. At
zero they both disappear, leaving just the separate commutants.
-/

noncomputable section

open Matrix Filter Kpz.LaxFamily Kpz.CurrentBound
open scoped Kronecker

namespace Kpz.Yangian.Mixed

variable {α β γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]

open Kpz.Profile.Cut


namespace Triple

variable {I J : Type}

def exclusive (A : I → PairM α δ) (B : J → PairM β δ) : I ⊕ J → PairM (α × β) δ :=
  Sum.elim (fun i => left α β δ (A i)) (fun j => right α β δ (B j))

lemma commutes {A : I → PairM α δ} {X : Mat α} (h : ∀ i, Commute X (entries A i))
    (i : I) : Commute (auxHom α δ X) (A i) := by
  refine ext_entry fun p q => ?_
  rw [entry_aux_mul,entry_mul_aux]
  exact (h (i,p,q)).eq

lemma exclusive_simple [Nonempty α] [Nonempty β] {A : I → PairM α δ} {B : J → PairM β δ}
    (ha : ScalarComm (entries A)) (hb : ScalarComm (entries B)) :
    ScalarComm (entries (exclusive A B)) :=
  fun X h => joint ha hb X (fun i => commutes h (.inl i)) (fun j => commutes h (.inr j))

def equations (D : I → PairM α δ) : Mat α →ₗ[ℂ] (ℂ × (I → PairM α δ)) :=
  (traceLinearMap α ℂ ℂ).prod
    (LinearMap.pi fun i => (adM (D i)).comp (auxHom α δ).toLinearMap)

lemma scalar_of_injective {D : I → PairM α δ} [Nonempty α]
    (hi : Function.Injective (equations D)) (X : Mat α)
    (hc : ∀ i, Commute (auxHom α δ X) (D i)) : ∃ c : ℂ, X = c • 1 := by
  refine ⟨ntr X,hi (Prod.ext ?_ (funext fun i => ?_))⟩
  · change trace X = trace (ntr X • 1)
    rw [trace_smul,trace_one, smul_eq_mul]
    have hn : (Fintype.card α:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    unfold ntr
    field_simp
  change adM (D i) (auxHom α δ X) = adM (D i) (auxHom α δ (ntr X • 1))
  rw [ad_eq_zero (hc i).symm.eq,map_smul,map_one, map_smul, ad_apply,
    mul_one,one_mul,sub_self,smul_zero]

variable {D : ℝ → ℝ → I → PairM α δ}

lemma curve {P : ℝ → I → PairM α δ} (h : ∀ i, QuadCurve (fun t => P t i)) :
    QuadraticFamily (fun t => equations (P t)) := by
  refine QuadCurve.of_apply fun X => (QuadCurve.const (trace X)).prod
    (QuadCurve.pi (g := fun t i => adM (P t i) (auxHom α δ X)) ?_)
  intro i
  have e : (fun t => adM (P t i) (auxHom α δ X)) =
      (fun t => (-adM (auxHom α δ X)) (P t i)) := by
    funext
    rw [LinearMap.neg_apply,ad_apply,ad_apply,neg_sub]
  rw [e]
  exact (h i).map _

theorem generic [Nonempty α] (a : ∀ i s, QuadCurve (fun t => D s t i))
    (b : ∀ i t, QuadCurve (fun s => D s t i))
    (h : ∀ X : Mat α, (∀ i, Commute (auxHom α δ X) (D 0 0 i)) → ∃ z : ℂ, X = z • 1) :
    ∀ᶠ t : ℝ in cofinite, ∀ X : Mat α, (∀ i, Commute (auxHom α δ X) (D t t i)) →
      ∃ z : ℂ, X = z • 1 := by
  have hi : Function.Injective (equations (D 0 0)) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro X hx
    refine center (h X fun i => ?_) (congrArg Prod.fst hx)
    have e : adM (D 0 0 i) (auxHom α δ X) = 0 := congrFun (congrArg Prod.snd hx) i
    exact (sub_eq_zero.mp e).symm
  filter_upwards [QuadraticFamily.diagonal (U:=fun t u => equations (D t u))
    (fun s => curve (P:=D s) fun i => a i s)
    (fun t => curve (P:=fun s => D s t) fun i => b i t) hi] with t ht
  exact scalar_of_injective ht

end Triple
end Kpz.Yangian.Mixed
