import Gacs.MeasuredSpins
import Gacs.Switching

/-!
# Exact reduction of the density matrix

For each pair of strings the generator below applies the read and write
instrument to the matrix unit, subtracts that unit at every clock, and
adds the commutator with the sum of Pauli strings. The map from parity
sectors intertwines both generators. Uniqueness of the finite linear ODE
then identifies their exponentials for every real time.
-/

open Finset

noncomputable section

namespace Gacs.Readout

theorem intertwine {X Y : Type*} [Fintype X] [Fintype Y]
    (A : Vec X →ₗ[ℂ] Vec X) (B : Vec Y →ₗ[ℂ] Vec Y) (M : Vec X →ₗ[ℂ] Vec Y)
    (h : ∀ z, M (A z) = B (M z)) (u : Vec X) (t : ℝ) :
    M (evolution A u t) = evolution B (M u) t := by
  let C := (M.restrictScalars ℝ).toContinuousLinearMap
  let D := (B.restrictScalars ℝ).toContinuousLinearMap
  have hd (v : ℝ) : HasDerivAt (fun y => M (evolution A u y))
      (B (M (evolution A u v))) v := by
    rw [← h]
    have hh := (hasDerivAt_const v C).clm_apply (evolves A u v)
    simp only [zero_apply, zero_add] at hh
    exact hh
  have he := ODE_solution_unique_univ (s := fun _ => Set.univ)
    (v := fun _ => D) (f := fun y => M (evolution A u y)) (g := evolution B (M u))
    (t₀ := 0) (fun _ => D.lipschitzWith.lipschitzOnWith) (fun v => ⟨hd v,trivial⟩)
    (fun v => ⟨evolves _ _ v,trivial⟩) (by simp)
  exact congrFun he t

abbrev Pair (S : Type*) := Config S × Config S

namespace Spins

variable {S I : Type*} [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]
  (s : Spins S I)

def other (A : Finset I) (a : Config S) (x : S) : Bool :=
  if s.mask A x then !a x else a x

def entry (e : Entry (Config S) I) : Pair S := (e.2, s.other e.1 e.2)

def lift : Model.State (Config S) I →ₗ[ℂ] Vec (Pair S) where
  toFun u := ∑ e, u e • atom (s.entry e)
  map_add' u v := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c u := by simp [Finset.smul_sum,mul_smul]

@[simp] theorem lift_atom (e : Entry (Config S) I) : s.lift (atom e) = atom (s.entry e) := by
  simp only [lift, LinearMap.coe_mk, AddHom.coe_mk, atom]
  simp [Pi.single_apply]

omit [Fintype S] [Fintype I] [DecidableEq I] in
@[simp] theorem entry_diag (x : Config S) : s.entry (∅,x) = (x,x) := by
  simp [entry,funext_iff,other]

omit [Fintype S] [Fintype I] in
theorem entry_ne {A : Finset I} (h : A ≠ ∅) (a b : Config S) : s.entry (A,a) ≠ (b,b) := by
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr h
  intro he
  have hx : a = b := congrArg Prod.fst he
  subst b
  have hg := congrArg (fun p : Pair S => p.2 (s.site i)) he
  simp [entry,other,s.mask_private,hi] at hg

theorem read_lift (u : Model.State (Config S) I) (x : Config S) :
    s.lift u (x,x) = u (∅,x) := by
  change (∑ e, u e • atom (s.entry e)) (x,x) = _
  rw [Finset.sum_apply, Finset.sum_eq_single (∅,x)]
  · simp [atom]
  · rintro ⟨A,a⟩ _ ha
    have h : (x,x) ≠ s.entry (A,a) := by
      by_cases he : A = ∅
      · subst A
        simpa [eq_comm] using ha
      · exact (s.entry_ne he a x).symm
    simp [atom,h]
  · simp

omit [Fintype S] [Fintype I] in
theorem other_right (i : I) (A : Finset I) (a : Config S) :
    s.other (toggle i A) a = s.flip i (s.other A a) := by
  funext x
  by_cases h : x ∈ s.arms i <;> cases ha : s.mask A x <;>
    simp [other,flip,mask_toggle,ha,h]

omit [Fintype S] [Fintype I] in
theorem other_left (i : I) (A : Finset I) (a : Config S) :
    s.other (toggle i A) (s.flip i a) = s.other A a := by
  funext x
  by_cases h : x ∈ s.arms i <;> cases ha : s.mask A x <;>
    simp [other,flip,mask_toggle,ha,h]

def agrees (p : Pair S) (j : S) := ∀ y ∈ s.inputs j, p.1 y = p.2 y

def allowed (p : Pair S) : Finset S := by
  classical
  exact univ.filter (s.agrees p)

omit [Fintype I] [DecidableEq I] in
theorem permitted (e : Entry (Config S) I) : s.allowed (s.entry e) = s.model.keep e.1 := by
  classical
  ext j
  rw [allowed,mem_filter, s.kept]
  simp only [mem_univ,true_and,agrees,entry,other]
  refine forall_congr' fun x => forall_congr' fun _ => ?_
  cases s.mask e.1 x <;> simp

omit [Fintype I] [DecidableEq I] in
theorem write_other (A : Finset I) (a : Config S) (j : S) (hj : j ∈ s.model.keep A) :
    s.write j (s.other A a) = s.other A (s.write j a) := by
  have he : s.rule (s.other A a) j = s.rule a j := by
    apply s.local_rule
    intro x hx
    simp [other,(s.kept _ _).mp hj x hx]
  funext x
  by_cases h : x = j
  · subst x
    simp [write,he,other,(s.kept _ _).mp hj _ (s.center j)]
  · simp [write,other,h]


/-- The sum of the projective read and conditional reset channels,
acting on a matrix unit. -/
def rings (p : Pair S) : Vec (Pair S) :=
  ∑ j ∈ s.allowed p, atom (s.write j p.1, s.write j p.2)

/-- The commutator `-i [X_i,·]` acting on a matrix unit. -/
def commutator (i : I) (p : Pair S) : Vec (Pair S) :=
  (-Complex.I) • (atom (s.flip i p.1,p.2) - atom (p.1,s.flip i p.2))

/-- The full Lindblad generator on matrix entries, without a restriction
to the parity sectors. -/
def lindblad (h : ℝ) : Vec (Pair S) →ₗ[ℂ] Vec (Pair S) :=
  columns fun p => s.rings p - (Fintype.card S : ℝ) • atom p +
    h • ∑ i, s.commutator i p

theorem lift_jump (a : Config S) (A : Finset I) :
    s.lift (s.model.jump (A,a)) = s.rings (s.entry (A,a)) := by
  rw [Model.jump, map_sum, rings, permitted]
  apply sum_congr rfl
  intro j hj
  rw [lift_atom]
  change atom (s.write j a,s.other A (s.write j a)) =
    atom (s.write j a, s.write j (s.other A a))
  rw [s.write_other A a j hj]

theorem lift_kick (a : Config S) (A : Finset I) (i : I) :
    s.lift (s.model.kick i (A,a)) = s.commutator i (s.entry (A,a)) := by
  rw [Model.kick, map_smul, map_sub, lift_atom, lift_atom]
  change (-Complex.I) • (atom (s.flip i a, s.other (toggle i A) (s.flip i a)) -
    atom (a, s.other (toggle i A) a)) = _
  rw [s.other_left,s.other_right]
  rfl

theorem lift_generator (h : ℝ) (v : Model.State (Config S) I) :
    s.lift (s.model.generator h v) = s.lindblad h (s.lift v) := by
  rw [← atom_decomp v]
  simp only [map_sum, map_smul]
  apply sum_congr rfl
  rintro ⟨A,a⟩ _
  rw [Model.generator, LinearMap.add_apply, LinearMap.smul_apply, Model.ideal_atom,
    Model.field_atom, map_add, map_sub, LinearMap.map_smul_of_tower,
    LinearMap.map_smul_of_tower, lift_jump, lift_atom, lindblad, columns_atom, map_sum]
  simp only [s.lift_kick]

theorem evolve (h : ℝ) (a : Config S) (t : ℝ) :
    s.lift (evolution (s.model.generator h) (Model.plain a) t) =
      evolution (s.lindblad h) (atom (a,a)) t := by
  rw [intertwine _ _ _ (s.lift_generator h), Model.plain, lift_atom, entry_diag]

def diagonal (v : Vec (Pair S)) : Vec (Config S) := fun a => v (a,a)

theorem diagonal_evolve (h : ℝ) (a x : Config S) (t : ℝ) :
    diagonal (evolution (s.lindblad h) (atom (a,a)) t) x =
      evolution (s.model.generator h) (Model.plain a) t (∅,x) := by
  rw [← s.evolve]
  exact s.read_lift _ _

omit [DecidableEq S] [Fintype I] in
theorem diagonal_blend (p : ℝ) (a b x : Config S) :
    blend (atom a) (atom b) p x =
      blend (Model.plain (I := I) a) (Model.plain b) p (∅,x) := by
  simp [blend,Model.plain,atom,Pi.single_apply]

theorem switching {h r T t : ℝ} {x y : Config S} {b : Bool}
    (hh : 0 ≤ h) (hr : s.model.Reads r)
    (hs : 16 * (Fintype.card I : ℝ) * h^2 ≤ 1)
    (hx : s.model.Returns x y T) (hy : s.model.Returns y (if b then x else y) T)
    (ht : 0 ≤ t) :
    let q := rate (Fintype.card I) h r
    (∑ a, ‖diagonal (evolution (s.lindblad h) (atom (x,x)) t) a -
        blend (atom x) (atom y) (chance b q t) a‖) ≤
      3 * (q * (4 + 2*T)) * Real.exp (4*q*t) := by
  dsimp only
  simp_rw [s.diagonal_evolve, diagonal_blend (I := I)]
  exact Model.switching hh hr hs hx hy ht

end Spins
end Gacs.Readout
