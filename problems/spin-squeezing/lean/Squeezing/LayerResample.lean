module

public import Squeezing.LayerDimer

@[expose] public section

/-!
# Conditioning on all but one hidden dimer

Every estimate on a single dimer with an arbitrary fixed external
offset extends to a sum over all dimers. We use this for both the
charge and the interaction energy, which fluctuate on different
scales before normalization.
-/

noncomputable section
namespace Squeezing.Layer.Thermal

open Exchange
namespace Dimer

variable {n : ℕ} {κ α ε : ℝ}

def E (κ α : ℝ) (f : Config (2*n) → ℝ) := ∑ x, weight κ α x * f x

theorem E_const (n : ℕ) (κ α a : ℝ) : E (n:=n) κ α (fun _ => a) = a := by
  rw [E,←Finset.sum_mul,sum_weight,one_mul]

theorem E_add (κ α : ℝ) (f g : Config (2*n) → ℝ) :
    E κ α (fun x => f x + g x) = E κ α f + E κ α g := by
  simp only [E,mul_add,Finset.sum_add_distrib]

theorem E_sub (κ α : ℝ) (f g : Config (2*n) → ℝ) :
    E κ α (fun x => f x - g x) = E κ α f - E κ α g := by
  simp only [E,mul_sub,Finset.sum_sub_distrib]

theorem E_mul (κ α a : ℝ) (f : Config (2*n) → ℝ) :
    E κ α (fun x => a*f x) = a*E κ α f := by
  rw [E,E,Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem E_mono (κ α : ℝ) {f g : Config (2*n) → ℝ} (h : ∀ x, f x ≤ g x) :
    E κ α f ≤ E κ α g :=
  Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (h _) (weight_pos _ _ _).le

theorem E_between (κ α : ℝ) {f : Config (2*n) → ℝ} {a b : ℝ}
    (h : ∀ x, a ≤ f x ∧ f x ≤ b) : a ≤ E κ α f ∧ E κ α f ≤ b :=
  ⟨(E_const n κ α a).symm.le.trans (E_mono κ α (fun x => (h x).1)),
   (E_mono κ α (fun x => (h x).2)).trans_eq (E_const n κ α b)⟩

theorem E_abs (κ α : ℝ) (f : Config (2*n) → ℝ) :
    |E κ α f| ≤ E κ α (fun x => |f x|) := by
  have h := Finset.abs_sum_le_sum_abs (fun x => weight κ α x*f x) Finset.univ
  simpa only [E,abs_mul,abs_of_pos (weight_pos _ _ _)] using h

theorem E_bound (κ α : ℝ) {f : Config (2*n) → ℝ} {a : ℝ} (h : ∀ x, |f x| ≤ a) :
    |E κ α f| ≤ a :=
  (E_abs _ _ f).trans ((E_mono κ α h).trans_eq (E_const n κ α a))

theorem E_pos (κ α : ℝ) {f : Config (2*n) → ℝ} (h : ∀ x, 0 < f x) :
    0 < E κ α f := Finset.sum_pos (fun _ _ => mul_pos (weight_pos _ _ _) (h _))
      Finset.univ_nonempty

theorem insert_law (κ α : ℝ) (i : Fin (n+1)) (y : Pair) (z : Words n) :
    law κ α (i.insertNth (α:=fun _ => Pair) y z) =
      law κ α z * prob κ α y := by
  rw [law,Fin.prod_univ_succAbove _ i]
  simp [law,mul_comm]

theorem insert_charge (i : Fin (n+1)) (y : Pair) (z : Words n) :
    (∑ k, amount (i.insertNth (α:=fun _ => Pair) y z k)) =
      (∑ k, amount (z k)) + amount y := by
  rw [Fin.sum_univ_succAbove _ i]
  simp [add_comm]

theorem single (i : Fin (n+1)) (f : Pair → ℝ → ℝ)
    (h : ∀ t, |∑ y, prob κ α y * f y (t + step (n+1)*amount y)| ≤ ε) :
    |E κ α (fun x => f (pairs (n+1) x i) (ell x))| ≤ ε := by
  let T := Fin.insertNthEquiv (fun _ : Fin (n+1) => Pair) i
  let g (z : Words (n+1)) := law κ α z *
    f (z i) (step (n+1)*(∑ k, amount (z k)))
  have he : E κ α (fun x => f (pairs (n+1) x i) (ell x)) = ∑ z, g z := by
    rw [←(pairs (n+1)).sum_comp g,E]
    simp only [ell,charge_sum,g,weight]
  have ht (y : Pair) (z : Words n) : g (T (y,z)) =
      law κ α z * (prob κ α y *
        f y (step (n+1)*(∑ k, amount (z k))+step (n+1)*amount y)) := by
    change g (i.insertNth (α:=fun _ => Pair) y z) = _
    unfold g
    rw [insert_law,insert_charge,Fin.insertNth_apply_same,mul_add,mul_assoc]
  rw [he,←T.sum_comp g,Fintype.sum_prod_type,Finset.sum_comm]
  simp_rw [ht,←Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ z : Words n, law κ α z * ε := by
      apply Finset.sum_le_sum
      intro z _
      rw [abs_mul,abs_of_pos (law_pos _ _ _)]
      exact mul_le_mul_of_nonneg_left (h _) (law_pos _ _ _).le
    _ = _ := by rw [←Finset.sum_mul,sum_law,one_mul]

theorem transfer (n : ℕ) (f : Pair → ℝ → ℝ)
    (h : ∀ t, |∑ y, prob κ α y * f y (t+step n*amount y)| ≤ ε) :
    |E κ α (fun x => ∑ i, f (pairs n x i) (ell x))| ≤ (n:ℝ)*ε := by
  cases n with
  | zero => simp [E]
  | succ n =>
    have he (i : Fin (n+1)) := single i f h
    simp only [E,Finset.mul_sum] at he ⊢
    rw [Finset.sum_comm]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => he i)).trans_eq
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem test (n : ℕ) (d : Pair → ℝ) (f g : ℝ → ℝ)
    (h : ∀ t, |∑ y, prob κ α y * (d y * f (t+step n*amount y) - g (t+step n*amount y))| ≤ ε) :
    |E κ α (fun x => (∑ i, d (pairs n x i)) * f (ell x)) -
      (n:ℝ)*E (n:=n) κ α (fun x => g (ell x))| ≤ (n:ℝ)*ε := by
  have ht := transfer n (fun y t => d y*f t - g t) h
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,←Finset.sum_mul] at ht
  rw [E_sub,E_mul] at ht
  exact ht

end Dimer
end Squeezing.Layer.Thermal
