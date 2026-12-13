import Gacs.OutputLaw

/-!
# The measured-spin generator preserves probability

The formula on pairs of strings is decomposed into read outcomes, one
vector map for each clock and result, together with a Hamiltonian term.
Its trace is conserved, and every measurement of the resulting diagonal
defines a probability law.
-/

open Finset
open scoped ComplexConjugate

noncomputable section

namespace Gacs.Readout

variable {X J : Type*} [DecidableEq X] [Fintype X]

def tr : Vec (X × X) →ₗ[ℂ] ℂ := ∑ x, LinearMap.proj (x,x)

omit [DecidableEq X] in
theorem tr_eq (v : Vec (X × X)) : tr v = ∑ x, v (x,x) := by
  simp [tr, LinearMap.sum_apply]

@[simp] theorem tr_atom (x y : X) : tr (atom (x,y)) = if x = y then 1 else 0 := by
  rw [tr_eq]
  by_cases h : x = y
  · subst y
    simp [atom,Pi.single_apply]
  · have he (a : X) : (a,a) ≠ (x,y) := by simp; grind
    simp [atom,h,he]

omit [Fintype X] [DecidableEq X] in
theorem left_sum [Fintype J] (f : J → Vec X) (v : Vec X) (a : ℂ) :
    outer (a • ∑ i, f i) v = a • ∑ i, outer (f i) v := by
  funext ⟨x,y⟩
  simp only [Vec,outer,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,sum_mul,mul_sum,mul_assoc]

omit [Fintype X] [DecidableEq X] in
theorem right_sum [Fintype J] (v : Vec X) (f : J → Vec X) (a : ℂ) :
    outer v (a • ∑ i, f i) = conj a • ∑ i, outer v (f i) := by
  funext ⟨x,y⟩
  simp only [Vec,outer,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,map_mul,map_sum,mul_sum]
  apply sum_congr rfl
  intros
  ring

namespace Spins

variable {S I : Type*} [Fintype S] [DecidableEq S] [Fintype I]
  (s : Spins S I)

def result (j : S) (a : Config S) : Config S :=
  fun x => if x ∈ s.inputs j then a x else false

omit [Fintype S] [Fintype I] in
theorem result_eq (p : Pair S) (j : S) :
    s.result j p.1 = s.result j p.2 ↔ s.agrees p j := by
  constructor
  · intro h x hx
    simpa [result,hx] using congrFun h x
  · intro h
    funext x
    by_cases hx : x ∈ s.inputs j
    · simp [result,hx,h x hx]
    simp [result,hx]

def instrument (x : S × Config S) : Op (Config S) :=
  columns fun a => if s.result x.1 a = x.2 then atom (s.write x.1 a) else 0

def action (h : ℝ) : Op (Config S) :=
  columns fun a => ((-Complex.I) * (h:ℂ)) • ∑ i, atom (s.flip i a)

omit [Fintype I] in
theorem instrument_pair (x : S × Config S) (a b : Config S) :
    sandwich (s.instrument x) (s.instrument x) (atom (a,b)) =
      if s.result x.1 a = x.2 then
        (if s.result x.1 b = x.2 then atom (s.write x.1 a,s.write x.1 b) else 0) else 0 := by
  simp only [sandwich,columns_atom,instrument]
  split_ifs
  · exact outer_atom _ _
  all_goals funext ⟨i,j⟩; simp [outer]

omit [Fintype I] in
theorem instrument_sum (a b : Config S) :
    (∑ x, sandwich (s.instrument x) (s.instrument x) (atom (a,b))) = s.rings (a,b) := by
  classical
  rw [Fintype.sum_prod_type,rings,allowed,sum_filter]
  apply sum_congr rfl
  intro j _
  simp only [instrument_pair, sum_ite_eq,mem_univ,ite_true,← result_eq]
  simp [eq_comm]

theorem commutator_sum (a b : Config S) (h : ℝ) :
    sandwich (s.action h) LinearMap.id (atom (a,b)) +
      sandwich LinearMap.id (s.action h) (atom (a,b)) =
        h • ∑ i, s.commutator i (a,b) := by
  simp only [sandwich,columns_atom,LinearMap.id_apply,action,left_sum,right_sum,
    outer_atom,map_mul,map_neg,Complex.conj_I,Complex.conj_ofReal,neg_neg]
  simp only [smul_sum,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [commutator,← Complex.coe_smul]
  module

theorem master_eq (h : ℝ) : s.lindblad h =
    master (s.action h) s.instrument - (Fintype.card S : ℝ) • LinearMap.id := by
  apply op_ext
  rintro ⟨a,b⟩
  simp only [lindblad,columns_atom,master,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,LinearMap.id_apply,LinearMap.sum_apply,instrument_sum,commutator_sum]
  abel


omit [Fintype I] in
theorem tr_rings (a b : Config S) :
    tr (s.rings (a,b)) = (Fintype.card S : ℝ) • tr (atom (a,b)) := by
  classical
  by_cases he : a = b
  · subst b
    have h : s.allowed (a,a) = univ := by ext; simp [allowed,agrees]
    simp [rings,h,map_sum, Complex.real_smul]
  have hx (j : S) (hj : j ∈ s.allowed (a,b)) : s.write j a ≠ s.write j b := by
    have hg : s.agrees (a,b) j := (mem_filter.mp hj).2
    intro h
    apply he
    funext x
    by_cases eq : x = j
    · subst x
      exact hg j (s.center j)
    simpa [write,eq] using congrFun h x
  rw [rings,map_sum,sum_eq_zero (fun j hj => by simp [hx j hj])]
  simp [he]

omit [Fintype I] in
theorem tr_commutator (a b : Config S) (i : I) :
    tr (s.commutator i (a,b)) = 0 := by
  have h : s.flip i a = b ↔ a = s.flip i b := (s.undo i).eq_iff
  simp [commutator,tr_atom,h]

theorem tr_generator (h : ℝ) (p : Pair S) :
    tr (s.lindblad h (atom p)) = 0 := by
  rcases p with ⟨a,b⟩
  simp [lindblad, map_sum, s.tr_rings, s.tr_commutator]

theorem law (h : ℝ) {t : ℝ} (ht : 0 ≤ t) (a : Config S) :
    Law (diagonal (evolution (s.lindblad h) (atom (a,a)) t)) := by
  have he (x : Config S) := master_nonneg (s.action h) s.instrument
    (Fintype.card S) ht a x
  constructor
  · rw [s.master_eq]
    exact fun x => (he x).1
  · rw [s.master_eq]
    exact fun x => (he x).2
  · change ∑ x, evolution _ _ _ (x,x) = _
    rw [← tr_eq,constant_mean _ _ (s.tr_generator h)]
    simp

end Spins
end Gacs.Readout
