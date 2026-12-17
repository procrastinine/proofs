import Kpz.ThermalCurrent.VertexTurn

/-!
# Bounds on iterated commutators in a single register

A list records the generators in a nested commutator. When its
norm is bounded by M times a power of D, the product rule adds
the two values of D and multiplies the prefactors. This keeps the
estimate independent of the register dimension and avoids choosing
a basis of irreducible sectors.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

namespace Sparse

variable {τ : Type} [Fintype τ] [DecidableEq τ]
    {T : Fin N → Matrix τ τ ℂ} {X Y : Matrix τ τ ℂ} {D E M K : ℝ}

def derivWord (T : Fin N → Matrix τ τ ℂ) (l : List (Fin N)) :
    Module.End ℂ (Matrix τ τ ℂ) :=
  (l.map fun a => adM (T a)).prod

theorem derivWord_nil (T : Fin N → Matrix τ τ ℂ) (X : Matrix τ τ ℂ) :
    derivWord T [] X = X := rfl

theorem derivWord_cons (T : Fin N → Matrix τ τ ℂ) (l : List (Fin N)) (a : Fin N)
    (X : Matrix τ τ ℂ) : derivWord T (a::l) X = adM (T a) (derivWord T l X) := rfl

theorem derivWord_last (T : Fin N → Matrix τ τ ℂ) (l : List (Fin N)) (a : Fin N)
    (X : Matrix τ τ ℂ) : derivWord T (l++[a]) X = derivWord T l (adM (T a) X) := by
  rw [derivWord,derivWord,List.map_append,List.prod_append,List.map_singleton,
    List.prod_singleton]
  rfl

structure Regular (T : Fin N → Matrix τ τ ℂ) (D M : ℝ) (X : Matrix τ τ ℂ) : Prop where
  radius : 0 ≤ D
  bound : ∀ l : List (Fin N), ‖derivWord T l X‖ ≤ D^l.length * M

namespace Regular

theorem norm (h : Regular T D M X) : ‖X‖ ≤ M := by
  simpa only [derivWord_nil,List.length_nil,pow_zero,one_mul] using h.bound []

theorem nonneg (h : Regular T D M X) : 0 ≤ M := (norm_nonneg _).trans h.norm

theorem derivative (h : Regular T D M X) (a : Fin N) :
    Regular T D (D*M) (adM (T a) X) := by
  refine ⟨h.radius,fun l => ?_⟩
  simpa only [derivWord_last,List.length_append,List.length_singleton,pow_succ,mul_assoc]
    using h.bound (l++[a])

theorem mono (h : Regular T D M X) (hd : D ≤ E) (hm : M ≤ K) :
    Regular T E K X := by
  refine ⟨h.radius.trans hd, fun l => (h.bound l).trans ?_⟩
  exact mul_le_mul (pow_le_pow_left₀ h.radius hd _) hm h.nonneg
    (pow_nonneg (h.radius.trans hd) _)

theorem smul (h : Regular T D M X) (z : ℂ) :
    Regular T D (‖z‖*M) (z • X) := by
  refine ⟨h.radius,fun l => ?_⟩
  rw [map_smul,norm_smul,mul_left_comm (D^l.length)]
  exact mul_le_mul_of_nonneg_left (h.bound l) (norm_nonneg _)

theorem sum {ι : Type} {s : Finset ι} {f : ι → Matrix τ τ ℂ} {m : ι → ℝ}
    (hd : 0 ≤ D) (h : ∀ b ∈ s, Regular T D (m b) (f b)) :
    Regular T D (∑ b ∈ s, m b) (∑ b ∈ s, f b) := by
  refine ⟨hd,fun l => ?_⟩
  rw [map_sum,Finset.mul_sum]
  exact norm_sum_le_of_le _ fun b hb => (h b hb).bound l

theorem sub (h : Regular T D M X) (g : Regular T D K Y) :
    Regular T D (M+K) (X-Y) := by
  refine ⟨h.radius,fun l => ?_⟩
  rw [map_sub,mul_add]
  exact (norm_sub_le ..).trans (add_le_add (h.bound l) (g.bound l))

theorem mul (h : Regular T D M X) (g : Regular T E K Y) :
    Regular T (D+E) (M*K) (X*Y) := by
  refine ⟨add_nonneg h.radius g.radius,fun l => ?_⟩
  induction l using List.reverseRecOn generalizing M K X Y with
  | nil =>
    rw [derivWord_nil,List.length_nil,pow_zero,one_mul]
    exact (norm_mul_le _ _).trans (mul_le_mul h.norm g.norm (norm_nonneg _) h.nonneg)
  | append_singleton l a ih =>
    rw [derivWord_last,ad_mul,map_add,List.length_append,List.length_singleton,pow_succ]
    refine (norm_add_le ..).trans ((add_le_add (ih (h.derivative a) g)
      (ih h (g.derivative a))).trans_eq ?_)
    ring

theorem constant (hc : ∀ a, Commute (T a) X) :
    Regular T 0 ‖X‖ X := by
  refine ⟨le_rfl,fun l => ?_⟩
  induction l using List.reverseRecOn with
  | nil => simp [derivWord_nil]
  | append_singleton l a _ => simp [derivWord_last,ad_eq_zero (hc a).eq]

theorem lift {L : Module.End ℂ (Matrix τ τ ℂ)} (h : Regular T D M X)
    (hc : ∀ a Z, L (adM (T a) Z) = adM (T a) (L Z))
    (hb : ∀ Z, ‖L Z‖ ≤ K * ‖Z‖) (hk : 0 ≤ K) :
    Regular T D (K*M) (L X) := by
  refine ⟨h.radius,fun l => ?_⟩
  have he : derivWord T l (L X) = L (derivWord T l X) := by
    induction l with
    | nil => rfl
    | cons a t ih => rw [derivWord_cons,derivWord_cons,ih,hc]
  rw [he,mul_left_comm (D^l.length)]
  exact (hb _).trans (mul_le_mul_of_nonneg_left (h.bound l) hk)

end Regular

end Sparse
end Kpz.ThermalCurrent
