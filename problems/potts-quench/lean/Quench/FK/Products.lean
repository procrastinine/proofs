module

public import Quench.FK.NetworkOrder

/-!
# Finite products with changing interactions

A strip may contain any finite sequence of imaginary-time evolutions.
To compare two such strips we approximate them by paths with the
same number of layers, inserting zero-duration evolutions when
needed. This gives positive correlations for two measurements
anywhere on a circle of piecewise constant couplings.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK.Network

open Matrix Potts Filter Topology

variable {E J C : Type*} [Fintype E] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]
  {L R A B : Matrix (J → C) (J → C) ℝ}

def layers (C : Type*) [Fintype C] [DecidableEq C] {n : ℕ} (p : Fin n → Layer J E) :=
  ringProduct fun i => Layer.matrix C (p i)

theorem layers_append {m n : ℕ} (p : Fin m → Layer J E) (z : Fin n → Layer J E) :
    layers C (Fin.append p z) = layers C p * layers C z := by
  have hl (i : Fin m) : Fin.append p z (Fin.castLE (Nat.le_add_right m n) i) = p i :=
    Fin.append_left p z i
  unfold layers ringProduct
  rw [List.ofFn_add, List.prod_append]
  simp only [hl, Fin.append_right]

/-- A pair of scaled products with the same number of finite time steps. -/
def DiscretePair (E : Type*) [Fintype E] (L R : Matrix (J → C) (J → C) ℝ) : Prop :=
  ∃ (n : ℕ) (p z : Fin (n+1) → Layer J E) (d e : ℝ),
    L = d • layers C p ∧ R = e • layers C z

theorem DiscretePair.mul (h : DiscretePair E L R) (g : DiscretePair E A B) :
    DiscretePair E (L * A) (R * B) := by
  obtain ⟨m,p,z,d,e,rfl,rfl⟩ := h
  obtain ⟨n,p',z',d',e',rfl,rfl⟩ := g
  refine ⟨m+1+n, Fin.append (m := m+1) (n := n+1) p p',
    Fin.append (m := m+1) (n := n+1) z z', d*d', e*e', ?_, ?_⟩ <;>
    rw [layers_append, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- Two simultaneous limits of equal-length products. -/
def PairLimit (E : Type*) [Fintype E] (L R : Matrix (J → C) (J → C) ℝ) : Prop :=
  ∃ a b : ℕ → Matrix (J → C) (J → C) ℝ,
    Tendsto a atTop (𝓝 L) ∧ Tendsto b atTop (𝓝 R) ∧ ∀ n, DiscretePair E (a n) (b n)

theorem PairLimit.mul (h : PairLimit E L R) (g : PairLimit E A B) :
    PairLimit E (L * A) (R * B) := by
  obtain ⟨a,b,ha,hb,hp⟩ := h
  obtain ⟨c,d,hc,hd,hq⟩ := g
  exact ⟨_,_,ha.mul hc,hb.mul hd,fun n => (hp n).mul (hq n)⟩

variable [Nonempty C]

theorem DiscretePair.associated (h : DiscretePair E L R) : Associated L R := by
  obtain ⟨n,p,z,d,e,rfl,rfl⟩ := h
  exact (layers_associated (C := C) ![p,z]).scale d e

theorem PairLimit.associated (h : PairLimit E L R) : Associated L R := by
  obtain ⟨a,b,ha,hb,hp⟩ := h
  exact Associated.limit ha hb (Eventually.of_forall fun n => (hp n).associated)

theorem single_limit (P : Network J E) {u : ℝ} (hu : 0 ≤ u) (a : ℝ) :
    Tendsto (fun n => Real.exp (u * (a - P.shift)) • layers C
      (fun _ : Fin (n+1) => P.singleLayer hu n)) atTop (𝓝 (P.heat C a u)) := by
  simp only [layers, Layer.matrix, singleLayer, ringProduct_const, heat_eq]
  exact tendsto_const_nhds.smul (P.kernel_limit u)

theorem pair_limit (P Q : Network J E) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (a b : ℝ) :
    PairLimit E (P.heat C a u) (Q.heat C b v) :=
  ⟨_,_,P.single_limit hu a,Q.single_limit hv b,fun n =>
    ⟨n,fun _ => P.singleLayer hu n,fun _ => Q.singleLayer hv n,_,_,rfl,rfl⟩⟩

/-- A finite product of heat kernels of possibly different Hamiltonians. -/
inductive Evolution (E : Type*) [Fintype E] : Matrix (J → C) (J → C) ℝ → Prop
  | single (P : Network J E) (a : ℝ) {u : ℝ} (hu : 0 ≤ u) : Evolution E (P.heat C a u)
  | mul {L R : Matrix (J → C) (J → C) ℝ} : Evolution E L → Evolution E R → Evolution E (L*R)

namespace Evolution

theorem left (h : Evolution E L) : PairLimit E L 1 := by
  induction h with
  | single P a hu => simpa only [heat_zero] using pair_limit (C := C) P P hu le_rfl a 0
  | mul _ _ ih ih' => simpa only [one_mul] using ih.mul ih'

theorem right (h : Evolution E R) : PairLimit E 1 R := by
  induction h with
  | single P a hu => simpa only [heat_zero] using pair_limit (C := C) P P le_rfl hu 0 a
  | mul _ _ ih ih' => simpa only [one_mul] using ih.mul ih'

theorem associated (h : Evolution E L) (g : Evolution E R) : Associated L R := by
  simpa only [one_mul, mul_one] using (h.left.mul g.right).associated

theorem nonnegative (h : Evolution E L) : ∀ i j, 0 ≤ L i j := by
  induction h with
  | single P a hu => exact P.heat_nonneg a hu
  | mul _ _ ih ih' =>
    exact fun i j => sum_nonneg fun k _ => mul_nonneg (ih i k) (ih' k j)

theorem diagonal (h : Evolution E L) : ∀ i, 0 < L i i := by
  induction h with
  | single P a hu => exact P.heat_diagonal a hu
  | mul h g ih ih' =>
    exact fun i => sum_pos' (fun k _ => mul_nonneg (h.nonnegative i k) (g.nonnegative k i))
      ⟨i,mem_univ i,mul_pos (ih i) (ih' i)⟩

theorem trace_positive (h : Evolution E L) : 0 < trace L :=
  sum_pos (fun i _ => h.diagonal i) univ_nonempty

end Evolution

end Quench.FK.Network
