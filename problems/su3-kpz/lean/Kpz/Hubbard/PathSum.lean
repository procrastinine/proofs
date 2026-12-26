import Kpz.Hubbard.Strands
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Powers of the energy as sums over closed paths

A matrix with nonnegative entries whose nonzero entries belong to allowed steps, and which does not depend on the spins, gives equal weights to a path and to the path with the spins of the
first strand reversed. Hence the correlation of the spin of the first site with the total spin is a sum of nonnegative terms.
-/

noncomputable section
namespace Kpz.Hubbard
open Finset Matrix

section Powers
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ)

/-- The product of the matrix elements along a path. -/
def pathWeight {n : ℕ} (c : Fin (n+1) → ι) : ℝ := ∏ i : Fin n, M (c i.castSucc) (c i.succ)

theorem pow_path (n : ℕ) (a b : ι) : (M^n) a b = ∑ c : Fin (n+1) → ι, if c 0 = a ∧ c (Fin.last n) = b then pathWeight M c else 0 := by
  induction n generalizing a with
  | zero =>
    have h : ∀ c : Fin 1 → ι, (if c 0 = a ∧ c (Fin.last 0) = b then pathWeight M c else 0) = if c = (fun _ => a) then (if a = b then 1 else 0) else 0 := fun c => by
      have hw : pathWeight M c = 1 := prod_empty
      by_cases hc : c = fun _ => a
      · subst hc
        rw [ite_eq_left rfl,hw]
        by_cases hab : a = b
        · rw [ite_eq_left ⟨rfl,hab⟩,ite_eq_left hab]
        · rw [ite_eq_right (fun hh => hab hh.2),ite_eq_right hab]
      · rw [ite_eq_right hc,ite_eq_right]
        rintro ⟨h₁,_⟩
        exact hc (funext fun i => by rw [Subsingleton.elim i 0,h₁])
    rw [sum_congr rfl fun c _ => h c,sum_ite_eq',ite_eq_left (mem_univ _),pow_zero,Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ',Matrix.mul_apply,← (Fin.consEquiv fun _ => ι).sum_comp,Fintype.sum_prod_type]
    have h : ∀ (e : ι) (c : Fin (n+1) → ι), (if (Fin.consEquiv fun _ => ι) (e,c) 0 = a ∧ (Fin.consEquiv fun _ => ι) (e,c) (Fin.last (n+1)) = b then pathWeight M ((Fin.consEquiv fun _ => ι) (e,c)) else 0) =
        if e = a then (if c (Fin.last n) = b then M a (c 0)*pathWeight M c else 0) else 0 := fun e c => by
      have hw : pathWeight M ((Fin.consEquiv fun _ => ι) (e,c)) = M e (c 0)*pathWeight M c := Fin.prod_univ_succ _
      change (if e = a ∧ c (Fin.last n) = b then _ else 0) = _
      rw [hw]
      by_cases he : e = a
      · by_cases hb : c (Fin.last n) = b
        · rw [ite_eq_left ⟨he,hb⟩,ite_eq_left he,ite_eq_left hb,he]
        · rw [ite_eq_right (fun hh => hb hh.2),ite_eq_left he,ite_eq_right hb]
      · rw [ite_eq_right (fun hh => he hh.1),ite_eq_right he]
    simp only [h]
    rw [sum_eq_single a (fun e _ he => sum_eq_zero fun c _ => ite_eq_right he) (fun hh => (hh (mem_univ a)).elim)]
    simp only [ite_true,ih,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun c _ => ?_
    by_cases hb : c (Fin.last n) = b
    · rw [ite_eq_left hb,sum_eq_single (c 0) (fun e _ he => by rw [ite_eq_right (fun hh => he hh.1.symm),mul_zero]) (fun hh => (hh (mem_univ _)).elim),ite_eq_left ⟨rfl,hb⟩]
    · rw [ite_eq_right hb]
      exact sum_eq_zero fun e _ => by rw [ite_eq_right (fun hh => hb hh.2),mul_zero]

/-- The trace of a power with a diagonal factor as a sum over closed paths. -/
theorem trace_path (f : ι → ℝ) (n : ℕ) : ∑ a, f a*(M^n) a a = ∑ c : Fin (n+1) → ι, if c 0 = c (Fin.last n) then f (c 0)*pathWeight M c else 0 := by
  simp only [pow_path,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_eq_single (c 0) (fun a _ ha => by rw [ite_eq_right (fun hh => ha hh.1.symm),mul_zero]) (fun hh => (hh (mem_univ _)).elim)]
  by_cases hc : c 0 = c (Fin.last n)
  · rw [ite_eq_left hc,ite_eq_left ⟨rfl,hc.symm⟩]
  · rw [ite_eq_right hc,ite_eq_right (fun hh => hc hh.2.symm),mul_zero]

end Powers

variable {k : ℕ}

/-- A matrix on the states of a chain with nonnegative entries that belong to allowed steps and do not decrease if joined spins are reversed. -/
structure StepMatrix (M : Matrix (State k) (State k) ℝ) : Prop where
  nonneg : ∀ a b, 0 ≤ M a b
  allowed : ∀ a b, M a b ≠ 0 → a = b ∨ ∃ x, HopAt x a b
  turned : ∀ a b (F : Fin (k+1) × Bool → Bool), Closed a b F → M a b ≤ M (reversed (fun y => F (y,false)) a) (reversed (fun y => F (y,true)) b)

namespace StepMatrix
variable {M N : Matrix (State k) (State k) ℝ} (h : StepMatrix M)
include h

theorem weight_nonneg {n : ℕ} (c : Path k n) : 0 ≤ pathWeight M c := prod_nonneg fun _ _ => h.nonneg _ _

theorem weight_allowed {n : ℕ} {c : Path k n} (hc : pathWeight M c ≠ 0) : Allowed c := fun i => h.allowed _ _ (prod_ne_zero_iff.mp hc i (mem_univ i))

theorem weight_turn {n : ℕ} (c : Path k n) : pathWeight M (turnStrand c) = pathWeight M c := by
  have key (c : Path k n) : pathWeight M c ≤ pathWeight M (turnStrand c) := prod_le_prod₀ (fun _ _ => h.nonneg _ _) fun i _ => h.turned _ _ _ (strand_closed c i)
  exact le_antisymm ((key _).trans (by rw [turnStrand_involutive])) (key c)

/-- The correlation of the first spin with the total spin is the correlation of the first spin with its strand. -/
theorem strand_sum (n : ℕ) : ∑ a : State k, ((twiceSpin (a 0)*stateSpin a : ℤ):ℝ)*(M^n) a a =
    ∑ c : Path k n, if c 0 = c (Fin.last n) then ((twiceSpin (c 0 0)*strandSpin c : ℤ):ℝ)*pathWeight M c else 0 := by
  rw [trace_path M (fun a => ((twiceSpin (a 0)*stateSpin a : ℤ):ℝ))]
  let f : Path k n → ℝ := fun c => if c 0 = c (Fin.last n) then ((twiceSpin (c 0 0)*stateSpin (c 0) : ℤ):ℝ)*pathWeight M c else 0
  let g : Path k n → ℝ := fun c => if c 0 = c (Fin.last n) then ((twiceSpin (c 0 0)*strandSpin c : ℤ):ℝ)*pathWeight M c else 0
  have h₁ : ∑ c, f (turnStrand c) = ∑ c, f c := Equiv.sum_comp (Function.Involutive.toPerm _ (turnStrand_involutive (k:=k) (n:=n))) f
  have h₂ (c : Path k n) : f c+f (turnStrand c) = 2*g c := by
    by_cases hc : c 0 = c (Fin.last n)
    · have hc' := turnStrand_closed hc
      simp only [f,g]
      rw [ite_eq_left hc,ite_eq_left hc',ite_eq_left hc,h.weight_turn,turn_first,turn_total]
      push_cast
      ring
    · have hc' : turnStrand c 0 ≠ turnStrand c (Fin.last n) := fun hh => hc (by
        have := turnStrand_closed hh
        rwa [turnStrand_involutive] at this)
      simp only [f,g]
      rw [ite_eq_right hc,ite_eq_right hc',ite_eq_right hc]
      ring
  have h₃ : ∑ c, f c+∑ c, f (turnStrand c) = 2*∑ c, g c := by
    rw [← sum_add_distrib,mul_sum]
    exact sum_congr rfl fun c _ => h₂ c
  change ∑ c, f c = ∑ c, g c
  linarith

/-- The correlation of the first spin with the total spin is at least the weight of the paths without hops across the first bond that start with one electron on the first site. -/
theorem strand_bound (h₀ : ∀ a b, 0 ≤ N a b) (hN : ∀ a b, N a b ≤ M a b) (hf : ∀ a b, N a b ≠ 0 → a 0 = b 0) (n : ℕ) :
    ∑ a : State k, (if Single (a 0) then 1 else 0)*(N^n) a a ≤ ∑ a : State k, ((twiceSpin (a 0)*stateSpin a : ℤ):ℝ)*(M^n) a a := by
  rw [h.strand_sum,trace_path N (fun a => if Single (a 0) then 1 else 0)]
  refine sum_le_sum fun c _ => ?_
  by_cases hc : c 0 = c (Fin.last n)
  · rw [ite_eq_left hc,ite_eq_left hc]
    have hle : pathWeight N c ≤ pathWeight M c := prod_le_prod₀ (fun _ _ => h₀ _ _) fun _ _ => hN _ _
    by_cases hw : pathWeight M c = 0
    · have : pathWeight N c = 0 := le_antisymm (hw ▸ hle) (prod_nonneg fun _ _ => h₀ _ _)
      rw [hw,this,mul_zero,mul_zero]
    · have hs : (0:ℝ) ≤ ((twiceSpin (c 0 0)*strandSpin c : ℤ):ℝ) := by exact_mod_cast strand_nonneg (h.weight_allowed hw) hc
      by_cases hz : pathWeight N c = 0
      · rw [hz,mul_zero]
        exact mul_nonneg hs (h.weight_nonneg c)
      · by_cases hq : Single (c 0 0)
        · have hl := strand_line (c:=c) (fun i => hf _ _ (prod_ne_zero_iff.mp hz i (mem_univ i))) hq
          rw [ite_eq_left hq,hl,Int.cast_one]
          linarith
        · rw [ite_eq_right hq,zero_mul]
          exact mul_nonneg hs (h.weight_nonneg c)
  · rw [ite_eq_right hc,ite_eq_right hc]

end StepMatrix

/-- Hops with nonnegative rates and a function of the occupations of the sites. -/
def stepMatrix (t : Fin k → ℝ) (v : Fin (k+1) → Fin 4 → ℝ) : Matrix (State k) (State k) ℝ := fun a b => (∑ x, if HopAt x a b then t x else 0)+if a = b then ∑ y, v y (a y) else 0

section Steps
variable {t t' : Fin k → ℝ} {v : Fin (k+1) → Fin 4 → ℝ}

theorem stepMatrix_nonneg (ht : ∀ x, 0 ≤ t x) (hv : ∀ y p, 0 ≤ v y p) (a b : State k) : 0 ≤ stepMatrix t v a b := by
  refine add_nonneg (sum_nonneg fun x _ => ?_) ?_
  · split
    exacts [ht x,le_rfl]
  · split
    exacts [sum_nonneg fun y _ => hv _ _,le_rfl]

theorem stepMatrix_step (ht : ∀ x, 0 ≤ t x) (hv : ∀ y p, 0 ≤ v y p) (hs : ∀ y, v y 1 = v y 2) : StepMatrix (stepMatrix t v) where
  nonneg := stepMatrix_nonneg ht hv
  allowed a b hab := by
    by_contra hh
    rw [not_or,not_exists] at hh
    exact hab (by rw [stepMatrix,ite_eq_right hh.1,add_zero]; exact sum_eq_zero fun x _ => ite_eq_right (hh.2 x))
  turned a b F hF := by
    refine add_le_add (sum_le_sum fun x _ => ?_) ?_
    · by_cases hx : HopAt x a b
      · rw [ite_eq_left hx,ite_eq_left (hx.reversed hF)]
      · rw [ite_eq_right hx]
        split
        exacts [ht x,le_rfl]
    · by_cases hab : a = b
      · subst hab
        rw [ite_eq_left rfl,ite_eq_left (reversed_same hF)]
        refine (sum_congr rfl fun y _ => ?_).le
        have key : ∀ (f : Bool) (p : Fin 4), v y p = v y (turnIf f p) := by
          intro f p
          cases f
          · rfl
          · fin_cases p
            exacts [rfl,hs y,(hs y).symm,rfl]
        exact key _ _
      · rw [ite_eq_right hab]
        split
        exacts [sum_nonneg fun y _ => hv _ _,le_rfl]

/-- The bound for two sets of rates if the smaller rates vanish on the first bond. -/
theorem step_bound (h₀ : ∀ x, 0 ≤ t' x) (ht : ∀ x, t' x ≤ t x) (hf : ∀ x : Fin k, x.castSucc = 0 → t' x = 0) (hv : ∀ y p, 0 ≤ v y p) (hs : ∀ y, v y 1 = v y 2) (n : ℕ) :
    ∑ a : State k, (if Single (a 0) then 1 else 0)*((stepMatrix t' v)^n) a a ≤ ∑ a : State k, ((twiceSpin (a 0)*stateSpin a : ℤ):ℝ)*((stepMatrix t v)^n) a a := by
  refine (stepMatrix_step (fun x => (h₀ x).trans (ht x)) hv hs).strand_bound (stepMatrix_nonneg h₀ hv) (fun a b => add_le_add_left (sum_le_sum fun x _ => ?_) _) (fun a b hab => ?_) n
  · split
    exacts [ht x,le_rfl]
  · by_contra hh
    refine hab ?_
    rw [stepMatrix,ite_eq_right (fun h => hh (congrFun h 0)),add_zero]
    refine sum_eq_zero fun x _ => ?_
    by_cases hx : HopAt x a b
    · by_cases hx₀ : x.castSucc = 0
      · rw [ite_eq_left hx,hf x hx₀]
      · exact (hh (hx.1 0 (Ne.symm hx₀) (Fin.succ_ne_zero x).symm)).elim
    · rw [ite_eq_right hx]

end Steps
end Kpz.Hubbard
