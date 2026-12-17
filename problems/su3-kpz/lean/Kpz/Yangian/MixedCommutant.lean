import Kpz.Yangian.MixedKernel

/-!
# Generic simplicity of the pair of ordered rows

At infinite separation, the two individual rows have scalar commutant
on their own factors. The quadratic pencil argument then gives scalar
commutant for the two shifted products at every parameter outside a
finite set. There is no need for an irreducible tensor product of spins.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.CurrentBound
open scoped Kronecker

namespace Kpz.Yangian.Mixed

variable {α β γ : Type} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
  {I J : Type}

open Kpz.Profile.Cut

variable {N : ℕ} {G : LieAlg N} {V : Rep G γ}

namespace Row

variable (A : Row V α) (B : Row V β)

def test (U W : ℝ → PairM (α × β) γ) :
    A.Joint B →ₗ[ℂ] (ℝ → PairM (α × β) γ) × (ℝ → PairM (α × β) γ) :=
  (LinearMap.pi fun x => (adM (U x)).comp (A.hom B)).prod
    (LinearMap.pi fun x => (adM (W x)).comp (A.hom B))

def commutant (t : ℝ) :=
  A.test B (fun x => A.first x * B.farB t x) (fun x => A.farA t x * B.second x)

def traced : A.Joint B →ₗ[ℂ] ℂ where
  toFun X := trace X.val
  map_add' X Y := trace_add X.val Y.val
  map_smul' c X := trace_smul c X.val

lemma commutant_quadratic : QuadraticFamily (A.commutant B) := by
  let U := fun x : ℝ => A.first x * (B.linB + (2*(x:ℂ)) • 1)
  let W := fun x : ℝ => (-(A.linA + (2*(x:ℂ)) • 1)) * B.second x
  let Z := fun x : ℝ => A.first x * B.second x
  refine ⟨A.test B U W,A.test B Z Z,fun t X => Prod.ext ?_ ?_⟩
  · funext x
    change adM (A.first x * B.farB t x) (A.M B X) =
      adM (A.first x * B.farB 0 x) (A.M B X) +
      (t:ℂ) • adM (U x) (A.M B X) + (t:ℂ)^2 • adM (Z x) (A.M B X)
    rw [farB_zero]
    simp only [U,Z,farB,Coeff.far,eval_right,ad_apply,add_mul,mul_add,
      smul_mul_assoc,mul_smul_comm,mul_one]
    module
  funext x
  change adM (A.farA t x * B.second x) (A.M B X) =
      adM (A.farA 0 x * B.second x) (A.M B X) +
      (t:ℂ) • adM (W x) (A.M B X) + (t:ℂ)^2 • adM (Z x) (A.M B X)
  rw [farA_zero]
  simp only [W,Z,farA,Coeff.far,eval_left,Complex.ofReal_neg,ad_apply,
    neg_mul,mul_neg,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul]
  module

variable [Nonempty α] [Nonempty β]

lemma commutant_simple : Function.Injective ((A.traced B).prod (A.commutant B 0)) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro X h
  have ht : trace X.val = 0 := congrArg Prod.fst h
  have ha (x : ℝ) : adM (A.first x * B.farB 0 x) (A.M B X) = 0 :=
    congrFun (congrArg (fun w => w.2.1) h) x
  have hb (x : ℝ) : adM (A.farA 0 x * B.second x) (A.M B X) = 0 :=
    congrFun (congrArg (fun w => w.2.2) h) x
  apply Subtype.ext
  apply center (X:=X.val) _ ht
  apply joint A.simple B.simple
  · intro x
    specialize ha x
    rw [farB_zero,mul_one] at ha
    exact (sub_eq_zero.mp ha).symm
  intro x
  specialize hb x
  rw [farA_zero,one_mul] at hb
  exact (sub_eq_zero.mp hb).symm

open Filter

theorem generic_commutant :
    ∀ᶠ t : ℝ in cofinite, ∀ X : A.Joint B, A.commutant B t X = 0 →
      ∃ c : ℂ, X.val = c • 1 := by
  have h := (QuadraticFamily.const (A.traced B)).prod (A.commutant_quadratic B)
  filter_upwards [h.cofinite_injective 0 (A.commutant_simple B)] with t ht X hx
  let z := ntr X.val
  have hz : A.traced B X = A.traced B (z • 1) := by
    rw [map_smul]
    change trace X.val = z * trace (1 : PairM α β)
    rw [trace_one]
    unfold z ntr
    have hn : (Fintype.card (α × β) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp
  have hi : A.commutant B t 1 = 0 := by
    have he : A.M B 1 = 1 := map_one _
    apply Prod.ext
    · funext x
      change adM _ (A.M B 1) = 0
      rw [he,ad_apply,mul_one,one_mul,sub_self]
    funext x
    change adM _ (A.M B 1) = 0
    rw [he,ad_apply,mul_one,one_mul,sub_self]
  have he : X = z • 1 := ht (Prod.ext hz
    (show A.commutant B t X = A.commutant B t (z • 1) by rw [hx,map_smul,hi,smul_zero]))
  exact ⟨z,congrArg Subtype.val he⟩

end Row
end Kpz.Yangian.Mixed
