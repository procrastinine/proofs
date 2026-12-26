import Kpz.Fluctuation.TimeGroup
import Kpz.ModeExclusion.PulseProducts

/-!
# A dense algebra of tests

A test is a finite linear combination of products of spin waves.
It can be evaluated in any window containing its support. We use
the common boxes for local products to make this independence
explicit before taking the fluctuation limit.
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

open Kpz.Transport Kpz.Fibre Kpz.Profile.Cut Kpz.ZeroMomentum

variable {q : Mat (Fin d)} {b : ℕ → ℤ} {t : ℝ} {X Y : ℕ → Hs d}

open UniformSpace

open Kpz.ModeExclusion.Quantum

variable {Z : ℕ → Hs d} {F : Window d L}

def IsTest (X : ℕ → Hs d) := ∃ (b : ℕ → ℤ) (L : ℕ → ℕ) (F : Window d L),
  Located b ∧ Sized L ∧ Basic F ∧ ∀ N, emb (b N) (L N) (F N) = X N

lemma IsTest.strong (h : IsTest X) : Strong X := by
  obtain ⟨b,L,F,hb,hL,hF,he⟩ := h
  exact (hF.reach.strong hb hL).congr (.of_forall he)

lemma IsTest.common (h : IsTest X) (g : IsTest Y) :
    ∃ (b : ℕ → ℤ) (L : ℕ → ℕ) (F G : Window d L),
      Located b ∧ Sized L ∧ Basic F ∧ Basic G ∧
      (∀ N, emb (b N) (L N) (F N) = X N) ∧ (∀ N, emb (b N) (L N) (G N) = Y N) := by
  obtain ⟨b,L,F,hb,hL,hF,he⟩ := h
  obtain ⟨c,R,G,hc,hR,hG,hf⟩ := g
  obtain ⟨a,K,A,B,ha,hK,hA,hB,eA,eB⟩ := common_window hb hL hF hc hR hG
  exact ⟨a,K,A,B,ha,hK,hA,hB,fun N => (eA N).trans (he N),fun N => (eB N).trans (hf N)⟩

lemma test_one : IsTest (fun _ => (Kpz.Setting.one : Hs d)) :=
  ⟨_,_,_,located_const 0,sized_zero,Basic.one,fun _ => Kpz.TraceState.setting_emb_one _ _⟩

lemma IsTest.add (h : IsTest X) (g : IsTest Y) : IsTest (fun N => X N + Y N) := by
  obtain ⟨b,L,F,G,hb,hL,hF,hG,he,hf⟩ := h.common g
  exact ⟨_,_,_,hb,hL,hF.add hG,fun N => by rw [emb_add,he,hf]⟩

lemma IsTest.smul (h : IsTest X) (c : ℂ) : IsTest (fun N => c • X N) := by
  obtain ⟨b,L,F,hb,hL,hF,he⟩ := h
  exact ⟨_,_,_,hb,hL,hF.smul c,fun N => by rw [emb_smul,he]⟩

def tests (d : ℕ) [NeZero d] : Submodule ℂ (ℕ → Hs d) where
  carrier := {X | IsTest X}
  zero_mem' := by
    change IsTest (fun _ => (0 : Hs d))
    simpa using (test_one (d:=d)).smul 0
  add_mem' hx hy := IsTest.add hx hy
  smul_mem' z _ hx := IsTest.smul hx z

abbrev TestSeq (d : ℕ) [NeZero d] := ↥(tests d)

lemma istest (x : TestSeq d) : IsTest x.val := x.property

def vacuum (d : ℕ) [NeZero d] : TestSeq d := ⟨_,test_one⟩

def realize (d : ℕ) [NeZero d] : TestSeq d →ₗ[ℂ] Space d :=
  (includeStream d).comp (Submodule.inclusion (show tests d ≤ streams d from
    fun _ h => IsTest.strong h))

lemma realize_eq (x : TestSeq d) : realize d x = (istest x).strong.vec := rfl

lemma realize_dense (d : ℕ) [NeZero d] : DenseRange (realize d) := by
  intro x
  obtain ⟨X,hx,rfl⟩ := representative x
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨b,L,F,hb,hL,hF,he⟩ := hx (ε/2) (half_pos hε)
  let y : TestSeq d := ⟨fun N => emb (b N) (L N) (F N),b,L,F,hb,hL,hF,fun _ => rfl⟩
  refine ⟨_,Set.mem_range_self y,?_⟩
  rw [dist_eq_norm,realize_eq]
  exact (le_of_tendsto (hx.vec_distance (istest y).strong)
    (he.mono fun _ h => h.le)).trans_lt (half_lt_self hε)

def localProduct (x y : Hs d) : Hs d :=
  limUnder atTop (fun n => (Factors.window n x y).product)

lemma product_emb (a : ℤ) (A B : ChainOp d n) :
    localProduct (emb a n A) (emb a n B) = emb a n (A*B) := by
  let f : Factors d := ⟨a,n,A,B⟩
  have h : Tendsto (fun i => (Factors.window i f.left f.right).product) atTop (𝓝 f.product) :=
    tendsto_const_nhds.congr' (f.eventually_fixed.mono fun _ h => h.2.2.1.symm)
  exact h.limUnder_eq

def localAdjoint (x : Hs d) : Hs d :=
  limUnder atTop (fun n : ℕ => emb (-(n:ℤ)) (2*n+1) (toMat (-(n:ℤ)) (2*n+1) x)ᴴ)

lemma adjoint_emb (a : ℤ) (A : ChainOp d n) :
    localAdjoint (emb a n A) = emb a n Aᴴ := by
  unfold localAdjoint
  apply Tendsto.limUnder_eq
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (a.natAbs+n)] with i hi
  let o := (a+i).toNat
  have ho : -(i:ℤ)+o = a := by unfold o;omega
  have hk : o+n ≤ 2*i+1 := by unfold o;omega
  have he : toMat (-(i:ℤ)) (2*i+1) (emb a n A) = padL d (-(i:ℤ)) (2*i+1) o n A := by
    rw [padL_apply,ho]
  rw [he,← pad_adjoint,emb_padL hk,ho]

lemma IsTest.product (h : IsTest X) (g : IsTest Y) :
    IsTest (fun N => localProduct (X N) (Y N)) := by
  obtain ⟨b,L,F,G,hb,hL,hF,hG,he,hf⟩ := h.common g
  exact ⟨_,_,_,hb,hL,hF.mul hG,fun N => by dsimp only; rw [← he,← hf,product_emb]⟩

lemma IsTest.adjoint (h : IsTest X) : IsTest (fun N => localAdjoint (X N)) := by
  obtain ⟨b,L,F,hb,hL,hF,he⟩ := h
  exact ⟨_,_,_,hb,hL,hF.adj,fun N => by dsimp only; rw [← he,adjoint_emb]⟩

def times (x y : TestSeq d) : TestSeq d := ⟨_,(istest x).product (istest y)⟩
def adj (x : TestSeq d) : TestSeq d := ⟨_,(istest x).adjoint⟩

end Kpz.Fluctuation
