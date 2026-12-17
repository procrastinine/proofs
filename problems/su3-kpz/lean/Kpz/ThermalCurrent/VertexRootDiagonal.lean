import Kpz.ThermalCurrent.VertexPowerWords

/-!
# Restriction to diagonal monomials

An invariant functional on products of commuting generators can
be recovered by testing only a distinguished subset. The criterion
below asks for a Lie algebra element for each omitted generator.
Its commutator replaces one distinguished generator by that
omitted one, and vanishes on the other distinguished generators.
Differentiating a monomial counts all copies of the generator
being replaced, while every other term needs one fewer arbitrary
factor.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent


namespace Branching

variable {I K : Type} {d : ℕ} {G : K → One d} {D : I → One d}
    {M A : One d} {L : One d →ₗ[ℂ] Matrix Unit Unit ℂ}

def monomial (G : K → One d) (v : List K) : One d := (v.map G).prod

lemma cons (G : K → One d) (i : K) (v : List K) :
    monomial G (i::v) = G i * monomial G v := rfl

lemma join (G : K → One d) (v w : List K) :
    monomial G (v++w) = monomial G v * monomial G w := by
  rw [monomial,List.map_append,List.prod_append]
  rfl

lemma last (G : K → One d) (v : List K) (i : K) :
    monomial G (v++[i]) = monomial G v * G i := by
  rw [join,cons,show monomial G [] = 1 by rfl,mul_one]

lemma monomial_commute (hc : ∀ j, Commute A (G j)) (v : List K) :
    Commute A (monomial G v) := by
  induction v with
  | nil => exact Commute.one_right _
  | cons i v ih => exact (hc i).mul_right ih

lemma perm {v w : List K} (he : v.Perm w) (hc : ∀ i j, Commute (G i) (G j)) :
    monomial G v = monomial G w := by
  induction he with
  | nil => rfl
  | cons i p ih => rw [cons,cons,ih]
  | swap i j v => rw [cons,cons,cons,cons,← mul_assoc,(hc j i).eq,mul_assoc]
  | trans _ _ ih ih' => exact ih.trans ih'

private lemma derive [DecidableEq I] {j : I}
    (hd : ∀ i k, Commute (D i) (D k)) (hc : ∀ i, Commute A (D i))
    (ha : adM M (D j) = A) (hz : ∀ i, i ≠ j → adM M (D i) = 0)
    (w : List I) : adM M (monomial D w) * D j =
      (w.count j:ℂ) • (monomial D w * A) := by
  induction w with
  | nil => simp [monomial, ad_apply]
  | cons i w ih =>
    rw [cons,ad_mul,add_mul,mul_assoc,mul_assoc,ih,mul_smul_comm,← mul_assoc (D i)]
    by_cases he : i = j
    · subst i
      rw [ha,List.count_cons_self,Nat.cast_add,Nat.cast_one,add_smul,one_smul,add_comm,
        ← mul_assoc A,(monomial_commute hc w).eq,mul_assoc (monomial D w),
        (hc j).eq,← mul_assoc,(monomial_commute (hd j) w).symm.eq]
    rw [hz i he,List.count_cons_of_ne he,zero_mul,zero_add]

def Allows (G : K → One d) (D : I → One d)
    (L : One d →ₗ[ℂ] Matrix Unit Unit ℂ) (k : K) : Prop :=
  ∃ j, G k = D j ∨ ∃ (M : One d) (c : ℂ), c ≠ 0 ∧
    (∀ X, L (adM M X) = 0) ∧
    (∀ t, adM M (G t) ∈ Submodule.span ℂ (Set.range G)) ∧
    adM M (D j) = c • G k ∧ (∀ i, i ≠ j → adM M (D i) = 0)

private lemma derivative (ha : ∀ t, adM M (G t) ∈ Submodule.span ℂ (Set.range G))
    (p v : List K) (h : ∀ w : List K, w.length = p.length + v.length →
      L (monomial G w) = 0) :
    L (monomial G p * adM M (monomial G v)) = 0 := by
  induction v generalizing p with
  | nil => simp [monomial,ad_apply]
  | cons i v ih =>
    rw [cons,ad_mul,mul_add,map_add,← mul_assoc (monomial G p) (G i),← last,
      ih (p++[i]) (fun w hw => h w (by simp at hw ⊢; omega)),add_zero]
    have hh := ha i
    generalize adM M (G i) = Q at hh ⊢
    induction hh using Submodule.span_induction with
    | mem A hA =>
      obtain ⟨k,rfl⟩ := hA
      rw [← cons,← join]
      exact h _ (by simp)
    | zero => rw [zero_mul,mul_zero,map_zero]
    | add _ _ _ _ he he' => rw [add_mul,mul_add,map_add,he,he',add_zero]
    | smul z _ _ he => rw [smul_mul_assoc,mul_smul_comm,map_smul,he,smul_zero]

theorem restriction (hd : ∀ i j, Commute (D i) (D j))
    (hc : ∀ k i, Commute (G k) (D i)) (hr : ∀ k, Allows G D L k)
    (h : ∀ w, L (monomial D w) = 0) (v : List K) : L (monomial G v) = 0 := by
  classical
  suffices hx : ∀ n : ℕ, ∀ (v : List K) (_ : v.length = n) (w : List I),
      L (monomial D w * monomial G v) = 0 by
    simpa only [show monomial D [] = 1 from rfl,one_mul] using hx _ v rfl []
  intro n
  induction n with
  | zero =>
    intro v hv w
    rw [List.length_eq_zero_iff.mp hv,show monomial G [] = 1 from rfl,mul_one,h]
  | succ n ih =>
    rintro (_ | ⟨k,v⟩) hv w
    · simp at hv
    have hv' : v.length = n := Nat.succ.inj hv
    rw [cons]
    obtain ⟨j,he | ⟨M,c,hn,hL,hM,ha,hz⟩⟩ := hr k
    · rw [he,← mul_assoc,← last]
      exact ih v hv' _
    have h₁ := hL (monomial D w * D j * monomial G v)
    have h₂ : L (monomial D w * D j * adM M (monomial G v)) = 0 := by
      have he := derivative (L:=L.comp (LinearMap.mulLeft ℂ (monomial D (w++[j]))))
        hM [] v (fun t ht => ih t (by simpa [hv'] using ht) _)
      simpa only [LinearMap.comp_apply,LinearMap.mulLeft_apply,last,
        show monomial G [] = 1 from rfl,one_mul] using he
    have hh (i : I) : Commute (c • G k) (D i) := by
      rw [Commute,SemiconjBy,smul_mul_assoc,mul_smul_comm,(hc k i).eq]
    rw [ad_mul,map_add,h₂,add_zero,ad_mul,derive hd hh ha hz,ha,
      mul_smul_comm,smul_smul,← add_smul,smul_mul_assoc,map_smul] at h₁
    rw [← mul_assoc]
    exact (smul_eq_zero.mp h₁).resolve_left (by
      rw [← add_one_mul]; exact mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero (w.count j)) hn)

end Branching
end Kpz.ThermalCurrent
