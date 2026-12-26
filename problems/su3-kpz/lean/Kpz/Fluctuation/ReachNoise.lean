import Kpz.Fluctuation.ReachWeight

/-!
# Predictions of individual spin increments

A measurement with finitely many bounded terms at the start of a
block gives a uniform bound on every coefficient of the new spin
sums. The same coefficients are themselves approximable by bounded
spin measurements.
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

structure Readable (X : Window d L) : Prop where
  bound : Controlled X
  reach : Reach X

variable {X Y : Window d L} {ε : ℝ}

lemma Basic.readable (h : Basic X) : Readable X := ⟨h.controlled,h.reach⟩

lemma Readable.add (h : Readable X) (g : Readable Y) : Readable (fun N => X N + Y N) :=
  ⟨h.bound.add g.bound,h.reach.add g.reach⟩

lemma Readable.mul (h : Readable X) (g : Readable Y) : Readable (fun N => X N * Y N) :=
  ⟨h.bound.mul g.bound,h.reach.mul g.reach h.bound⟩

omit [NeZero d] in
lemma Readable.adj (h : Readable X) : Readable (fun N => (X N)ᴴ) :=
  ⟨h.bound.adj,h.reach.adj⟩

lemma Readable.smul (h : Readable X) (c : ℂ) : Readable (fun N => c • X N) := by
  simpa only [Matrix.smul_mul,one_mul] using
    ((Basic.one (L:=L) (d:=d)).smul c).readable.mul h

lemma Readable.sub (h : Readable X) (g : Readable Y) : Readable (fun N => X N - Y N) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using h.add (g.smul (-1))

lemma Readable.pad (h : Readable X) (R : ℕ → ℕ) :
    Readable (L:=fun N => L N + R N) (fun N => Finite.padR (R N) (X N)) := by
  refine ⟨?_,h.reach.pad R⟩
  obtain ⟨c,hc,hC⟩ := h.bound
  refine ⟨c,hc,hC.mono fun N hN => ?_⟩
  let f : ChainOp d (L N) →⋆ₐ[ℂ] ChainOp d (L N + R N) :=
    { Finite.padR (R N) with map_star' := fun A => (pad_adj A).symm }
  exact (NonUnitalStarAlgHom.norm_apply_le f (X N)).trans hN

lemma readable_sum {ι : Type} (s : Finset ι) {F : ι → Window d L}
    (h : ∀ i ∈ s, Readable (F i)) : Readable (fun N => ∑ i ∈ s, F i N) :=
  ⟨controlled_sum s fun i hi => (h i hi).bound,reach_sum s fun i hi => (h i hi).reach⟩

lemma readable_model {ι : Type} [Fintype ι] {A : ∀ N, ι → ChainOp d (L N)}
    (h : ∀ i, Readable (fun N => A N i)) (he : 0 < ε) (i j : ι) :
    Readable (fun N => Estimate.model (A N) ε i j) := by
  have hp : Readable (fun N => Estimate.pair (A N) (A N)) :=
    readable_sum _ fun a _ => (h a).mul (h a).adj
  obtain ⟨hb,hr⟩ := weight_reachable hp.reach hp.bound (fun _ => Estimate.pair_pos _) he
  exact ((h i).adj.mul ⟨hb,hr⟩).mul (h j)

lemma readable_residual {A : ∀ N, Pair (Cfg d (L N)) d}
    (h : ∀ i j, Readable (fun N => ent (A N) i j)) (a b : Fin d) :
    Readable (fun N => ent (residual (A N)) a b) := by
  simp only [residual,ent_sub,ent_aux,ptrS_eq_sum]
  apply (h a b).sub
  by_cases hab : a = b
  · simp only [hab,ite_true]
    exact (readable_sum univ fun i _ => h i i).smul _
  simp only [hab,ite_false]
  simpa only [zero_smul] using ((Basic.one (d:=d) (L:=L)).smul 0).readable

lemma readable_noise {F : ∀ N, Colours (Cfg d (L N)) d}
    (h : ∀ i j, Basic (fun N => F N i j)) (he : 0 < ε) (t : ℝ) (i j a b : Fin d) :
    Readable (fun N => ent (noise (F N) ε t i j) a b) := by
  apply readable_residual
  intro x y
  simp only [ent_sub,ent_site,predict_entry]
  exact (Basic.one.smul _).readable.sub ((readable_model
    (A:=fun N => observed (F N)) (fun p => (h p.1 p.2).readable) he _ _).smul _)

end Kpz.Fluctuation
