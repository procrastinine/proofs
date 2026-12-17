import Kpz.ThermalCells.Offset

/-!
# Translation by one physical site

A state described using cells of length m has a canonical induced
representation on m copies of its Hilbert space. Translations move
the origin within the cell, translating the state by the number of
boundaries crossed. Time evolution acts separately at each origin.
-/

noncomputable section
open Finset Filter
open scoped InnerProductSpace Topology

namespace Kpz.ThermalTransport.Equilibrium

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : Equilibrium H) {m : ℕ} [NeZero m]

open Offset

abbrev Fibres (m : ℕ) (H : Type*) := PiLp 2 (fun _ : Fin m => H)

def inducedT (m : ℕ) [NeZero m] (x : ℤ) : Fibres m H →ₗᵢ[ℂ] Fibres m H where
  toFun a := WithLp.toLp 2 fun i => E.T (carry i x) (a (slot i x))
  map_add' a b := PiLp.ext fun i => map_add (E.T (carry i x)) _ _
  map_smul' c a := PiLp.ext fun i => (E.T (carry i x)).map_smul c _
  norm_map' a := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans
      (Equiv.sum_comp (perm m x) fun j => ‖a j‖^2)
    exact congrArg (fun z : ℝ => z^2) ((E.T (carry i x)).norm_map (a (slot i x)))

lemma inducedT_apply (x : ℤ) (a : Fibres m H) (i : Fin m) :
    E.inducedT m x a i = E.T (carry i x) (a (slot i x)) := rfl

lemma inducedT_zero (a : Fibres m H) : E.inducedT m 0 a = a := by
  apply PiLp.ext
  intro i
  rw [inducedT_apply,(origin i).1,(origin i).2,E.zero]

lemma inducedT_add (x y : ℤ) (a : Fibres m H) :
    E.inducedT m x (E.inducedT m y a) = E.inducedT m (x+y) a := by
  apply PiLp.ext
  intro i
  rw [inducedT_apply,inducedT_apply,inducedT_apply,E.add,(compose i x y).1,(compose i x y).2]

def inducedU (m : ℕ) (t : ℝ) : Fibres m H →L[ℂ] Fibres m H :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin m => H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => (E.U t).comp (PiLp.proj 2 _ i))

omit [NeZero m] in
lemma inducedU_apply (t : ℝ) (a : Fibres m H) (i : Fin m) :
    E.inducedU m t a i = E.U t (a i) := rfl

lemma induced_commute (x : ℤ) (t : ℝ) (a : Fibres m H) :
    E.inducedT m x (E.inducedU m t a) = E.inducedU m t (E.inducedT m x a) :=
  PiLp.ext fun i => E.commute (carry i x) t (a (slot i x))

theorem induced_group (m : ℕ) : Inputs.UGroup (E.inducedU m) where
  zero := by
    apply ContinuousLinearMap.ext
    intro a
    exact PiLp.ext fun i => E.time_zero (a i)
  add s t := by
    apply ContinuousLinearMap.ext
    intro a
    apply PiLp.ext
    intro i
    change E.U (s+t) (a i) = E.U s (E.U t (a i))
    rw [E.group.add]
    rfl
  adj t := by
    apply ContinuousLinearMap.ext
    intro a
    apply ext_inner_left ℂ
    intro b
    rw [ContinuousLinearMap.adjoint_inner_right,PiLp.inner_apply,PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => E.inner_U t (b i) (a i)
  cont a := by
    have ht : Continuous (fun t i => E.U t (a i)) := continuous_pi fun i => E.group.cont _
    exact (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin m => H)).symm.continuous.comp ht

def inducedCore (m : ℕ) : Submodule ℂ (Fibres m H) where
  carrier := {a | ∀ i, a i ∈ E.core}
  zero_mem' _ := E.core.zero_mem
  add_mem' ha hb i := E.core.add_mem (ha i) (hb i)
  smul_mem' z _ ha i := E.core.smul_mem z (ha i)

theorem induced_dense (m : ℕ) : Dense (E.inducedCore m : Set (Fibres m H)) := by
  let P := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin m => H)).symm
  have ha := DenseRange.piMap (fun _ : Fin m => E.dense.denseRange_val)
  have hb : DenseRange P := P.surjective.denseRange
  refine Dense.mono ?_ (hb.comp ha P.continuous)
  rintro _ ⟨f,rfl⟩
  exact fun i => (f i).property

omit [NeZero m] [CompleteSpace H] in
lemma derivative_fibres {f : ℝ → Fibres m H} {q : Fibres m H} {t : ℝ}
    (h : ∀ i, HasDerivAt (fun s => f s i) (q i) t) : HasDerivAt f q t := by
  let P := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => H)).symm
  have hh : HasDerivAt (fun s i => f s i) (fun i => q i) t := hasDerivAt_pi.mpr h
  exact P.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hh

omit [NeZero m] in
theorem induced_generator (a : Fibres m H) (ha : a ∈ E.inducedCore m) :
    ∃ b ∈ E.inducedCore m, ∀ t, HasDerivAt (fun s => E.inducedU m s a) (E.inducedU m t b) t := by
  choose b hb h using fun i => E.generator (a i) (ha i)
  exact ⟨WithLp.toLp 2 b,hb,fun t => derivative_fibres (fun i => h i t)⟩

end Kpz.ThermalTransport.Equilibrium
