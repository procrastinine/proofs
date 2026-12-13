module

public import Mbl.Heisenberg.Rotation.Secants
public import Mbl.Memory.Trace

/-!
# Entrywise control of an expansion term

Every leaf contributes the small factor exp(−Q). Each vertex contributes
at most one more unit to the logarithmic amplitude, besides the marked
losses at inverse vertices. The secant has a single extra factor that
grows exponentially in the number of vertices, independently of the
number of scales.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation.Tree

open Mbl.Memory Finset Real
open scoped Matrix.Norms.L2Operator

variable {b : Grid} {I J : Span} {d : Data b} {F : Corrections b}
  {q : ℕ} {A : Family b q} {W T K Q h : ℝ} {x y : Sample} {X Y Z : Tree b}

lemma Valid.weight_nodes (hv : X.Valid) : X.weight ≤ X.nodes := by
  induction hv <;> simp only [weight,nodes] <;> omega

lemma Valid.nodes_pos (hv : X.Valid) : 1 ≤ X.nodes := hv.weight_pos.trans hv.weight_nodes

lemma Valid.nodes_width (hv : X.Valid) : X.span.len ≤ (6*R+1)*X.nodes :=
  hv.width.trans (Nat.mul_le_mul_left _ hv.weight_nodes)

def slope (K : ℝ) (n : ℕ) := exp (500*K*n)

lemma slope_pos (K : ℝ) (n : ℕ) : 0 < slope K n := exp_pos _

lemma slope_mono (hk : 1 ≤ K) {m n : ℕ} (h : m ≤ n) : slope K m ≤ slope K n :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by linarith))

lemma slope_step (hk : 1 ≤ K) {n : ℕ} (hn : 1 ≤ n) :
    3*exp (250*K*((n+1:ℕ):ℝ)) + 3*slope K n ≤ slope K (n+1) := by
  have hm : exp (250*K*((n+1:ℕ):ℝ)) ≤ slope K n := by
    rw [slope,exp_le_exp,Nat.cast_succ]
    have he : (1:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hx : 6 ≤ exp (500*K) := by linarith [add_one_le_exp (500*K)]
  have he : slope K (n+1) = exp (500*K)*slope K n := by
    rw [slope,slope,← exp_add,Nat.cast_succ]
    congr 1
    ring
  rw [he]
  linarith [mul_le_mul_of_nonneg_right hx (slope_pos K n).le]

def logSize (Q : ℝ) (L : Key b → ℝ) (X : Tree b) (s : Config b.volume) : ℝ :=
  -Q*X.weight + X.peakLoss L s + X.nodes

private lemma leaf_estimate (hd : Prepared d W T K Q) (hk : 1 ≤ K)
    (hp : Comparison A d F K I x y h) {k : ℤ} (hm : k ∈ b.cells)
    (hs : (Span.initial b k).Within I) (δ s : Config b.volume) :
    Bound h (slope K 1) (-Q+1) (d.P k x s (xor s δ)) (d.P k y s (xor s δ)) := by
  have hi : k ∈ I.cells := hs.cells_subset (Span.mem_cells.mpr (by
    have := b.mem_cells.mp hm
    simp only [Span.initial,Span.expand]
    omega))
  obtain ⟨hx,hy⟩ := hp.fault_free hm hi
  have ha : b.around k R ⊆ I.sites b := by
    rw [← Span.initial_sites]
    exact hs.sites_subset b
  have hclose := (hd.regularity k hm x y hx hy hp.chart h hp.nonneg
    (fun z hz => hp.close z (ha hz))).2
  have hb : Bound h 1 (-Q) (d.P k x s (xor s δ)) (d.P k y s (xor s δ)) := by
    refine ⟨(entry_le_opNorm _ _ _).trans (hd.P_bound k hm x hx),
      (entry_le_opNorm _ _ _).trans (hd.P_bound k hm y hy),?_⟩
    rw [one_mul,← Matrix.sub_apply]
    exact (entry_le_opNorm _ _ _).trans hclose
  exact hb.mono hp.nonneg (one_le_exp_iff.mpr (by simp; linarith)) (by linarith)
    (slope_pos K _).le

private lemma factor_estimate (h : ℝ) (X Y : Tree b) (o : Bool) :
    Bound h 0 0 ((sign o * factor X Y : ℝ):ℂ) ((sign o * factor X Y : ℝ):ℂ) := by
  apply Bound.constant
  have hh : |sign o| = 1 := by cases o <;> simp [sign]
  rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,hh,one_mul]
  exact factor_norm X Y

/-- The secant proof requires regularity only on proper subintervals of I. -/
theorem Valid.scalar_bound (hv : X.Valid) (hd : Prepared d W T K Q) (hk : 1 ≤ K)
    (hp : Comparison A d F K I x y h) (hw : X.span.Within I) (s : Config b.volume) :
    Bound h (slope K X.nodes) (X.logSize Q (jointLoss d F x y) s)
      (X.scalar d F x s) (X.scalar d F y s) := by
  induction hv generalizing s with
  | @leaf k δ hm _ =>
    simpa only [nodes,logSize,peakLoss,weight,Nat.cast_one,mul_one,add_zero,scalar] using
      leaf_estimate hd hk hp hm hw δ s
  | @comm X Y o hx hy _ _ _ _ _ ihx ihy =>
    have hx' := ihx ((X.span.within_join_left Y.span).trans hw) (Y.endpoint s (!o))
    have hy' := ihy ((X.span.within_join_right Y.span).trans hw) (X.endpoint s o)
    refine (((factor_estimate h X Y o).mul hx').mul hy').mono hp.nonneg ?_ ?_
      (slope_pos _ _).le
    · rw [nodes]
      have hh := slope_step hk (n := X.nodes+Y.nodes) (by have := hx.nodes_pos; omega)
      refine le_trans ?_ hh
      linarith [slope_mono hk (Nat.le_add_right X.nodes Y.nodes),
        slope_mono hk (Nat.le_add_left Y.nodes X.nodes),slope_pos K (X.nodes+Y.nodes),
        exp_pos (250*K*((X.nodes+Y.nodes+1:ℕ):ℝ))]
    · simp only [logSize,weight,nodes,peakLoss,Nat.cast_add,Nat.cast_one]
      linarith
  | @inv0 X J l r hx hm hj ihx =>
    have hv := Valid.inv0 hx hm hj
    have hm' := hp.mult hd hk hx hm hw hv.nodes_pos hv.nodes_width .plain s
    have hx' := ihx ((hm.within hx.span).trans hw) s
    refine (hm'.mul hx').mono hp.nonneg ?_ ?_ (slope_pos _ _).le
    · simp only [nodes]
      linarith [slope_step hk hx.nodes_pos,slope_pos K X.nodes]
    · simp only [logSize,weight,nodes,peakLoss,Nat.cast_add,Nat.cast_one]
      exact le_of_eq (by ring)
  | @inv1 X Y J l r t hx hm hy ha hj ihx ihy =>
    have hv := Valid.inv1 (t := t) hx hm hy ha hj
    have hm' := hp.mult hd hk hx hm hw hv.nodes_pos hv.nodes_width .edge s
    have hx' := ihx ((hm.within hx.span).trans hw) s
    have hy' := (ihy (ha.inside.trans hw) (X.endpoint s t)).signed t
    refine ((hm'.mul hx').mul hy').mono hp.nonneg ?_ ?_ (slope_pos _ _).le
    · simp only [nodes]
      have hh := slope_step hk (n := X.nodes+Y.nodes) (by have := hx.nodes_pos; omega)
      refine le_trans ?_ hh
      linarith [slope_mono hk (Nat.le_add_right X.nodes Y.nodes),
        slope_mono hk (Nat.le_add_left Y.nodes X.nodes),slope_pos K (X.nodes+Y.nodes)]
    · simp only [logSize,weight,nodes,peakLoss,Nat.cast_add,Nat.cast_one]
      exact le_of_eq (by ring)
  | @inv2 X Y Z J l r t u hx hm hy ha hz hb hj ihx ihy ihz =>
    have hv := Valid.inv2 (t := t) (u := u) hx hm hy ha hz hb hj
    have hm' := hp.mult hd hk hx hm hw hv.nodes_pos hv.nodes_width .mixed s
    have hx' := ihx ((hm.within hx.span).trans hw) s
    have hy' := (ihy (ha.inside.trans hw) (X.endpoint s t)).signed t
    have hz' := (ihz (hb.inside.trans hw) (X.endpoint s u)).signed u
    refine (((hm'.mul hx').mul hy').mul hz').mono hp.nonneg ?_ ?_ (slope_pos _ _).le
    · simp only [nodes]
      let n := X.nodes+Y.nodes+Z.nodes
      have hh := slope_step hk (n := n) (by unfold n; have := hx.nodes_pos; omega)
      have h₁ := slope_mono hk (show X.nodes ≤ n by unfold n; omega)
      have h₂ := slope_mono hk (show Y.nodes ≤ n by unfold n; omega)
      have h₃ := slope_mono hk (show Z.nodes ≤ n by unfold n; omega)
      unfold n at *
      linarith
    · simp only [logSize,weight,nodes,peakLoss,Nat.cast_add,Nat.cast_one]
      exact le_of_eq (by ring)

end Mbl.Heisenberg.Rotation.Tree
