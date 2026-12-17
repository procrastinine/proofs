import Kpz.ModeExclusion.PulseTest

/-!
# Uniform estimates for products with different supports

A product of two local matrices can be formed in any larger box.
The trace-norm estimate survives when the two operators only converge
in Hilbert norm. With common operator bounds one also has Hilbert
norm convergence of the products.
-/
noncomputable section
open Matrix Finset Filter Topology Kpz.Rows Kpz.Setting Kpz.Lax Kpz.ThermalState
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.Braid Kpz.Profile.Cut
open scoped Matrix.Norms.L2Operator InnerProductSpace
namespace Kpz.ModeExclusion.Quantum
variable {d L m : ℕ} [NeZero d] {x y z : Hs d} {K : ℝ}

structure Factors (d : ℕ) where
  start : ℤ
  size : ℕ
  X : Obs d size
  Y : Obs d size

namespace Factors

variable (F G : Factors d)

def left : Hs d := emb F.start F.size F.X

def right : Hs d := emb F.start F.size F.Y

def product : Hs d := emb F.start F.size (F.X * F.Y)

def window (N : ℕ) (x y : Hs d) : Factors d :=
  ⟨-(N:ℤ),2*N+1,toMat (-(N:ℤ)) (2*N+1) x,toMat (-(N:ℤ)) (2*N+1) y⟩

lemma limit_left (x y : Hs d) : Tendsto (fun n => (window n x y).left) atTop (𝓝 x) := by
  simpa only [left,window,emb_toMat] using tendsto_EL_box x

lemma limit_right (x y : Hs d) : Tendsto (fun n => (window n x y).right) atTop (𝓝 y) := by
  simpa only [right,window,emb_toMat] using tendsto_EL_box y

lemma eventually_fixed : ∀ᶠ n in atTop,
    let J := window n F.left F.right
    J.left = F.left ∧ J.right = F.right ∧ J.product = F.product ∧
      ‖J.X‖ ≤ ‖F.X‖ ∧ ‖J.Y‖ ≤ ‖F.Y‖ := by
  filter_upwards [eventually_ge_atTop (F.start.natAbs + F.size)] with n hn
  let o := (F.start + n).toNat
  have ho : -(n:ℤ)+o = F.start := by unfold o;omega
  have hk : o+F.size ≤ 2*n+1 := by unfold o;omega
  have he (X : Obs d F.size) : toMat (-(n:ℤ)) (2*n+1) (emb F.start F.size X) =
      padL d (-(n:ℤ)) (2*n+1) o F.size X := by rw [padL_apply,ho]
  dsimp only [window,left,right,product]
  rw [he,he,←padL_mul hk,emb_padL hk,emb_padL hk,emb_padL hk,ho]
  exact ⟨rfl,rfl,rfl,Experiment.norm_padL_le hk _ _,Experiment.norm_padL_le hk _ _⟩

omit [NeZero d] in
private lemma split (A B C D : Obs d L) :
    A * B - C * D = (A - C) * B + C * (B - D) := by
  rw [Matrix.sub_mul,Matrix.mul_sub]; abel

private lemma change_box (z : ℤ) (A B C D : Obs d L) :
    ‖observe d (emb z L (A*B))-observe d (emb z L (C*D))‖ ≤
    ‖emb z L A - emb z L C‖ * ‖emb z L B‖ + ‖emb z L C‖ * ‖emb z L B - emb z L D‖ := by
  rw [←map_sub,←emb_sub,←emb_sub,←emb_sub,split,emb_add,map_add]
  exact (norm_add_le _ _).trans (add_le_add (observe_product _ _ _) (observe_product _ _ _))

private lemma strong_box (z : ℤ) (A B C D : Obs d L) :
    ‖emb z L (A*B)-emb z L (C*D)‖ ≤
    ‖emb z L A - emb z L C‖ * ‖B‖ + ‖C‖ * ‖emb z L B - emb z L D‖ := by
  rw [←emb_sub,←emb_sub,←emb_sub,split,emb_add]
  apply (norm_add_le _ _).trans
  rw [norm_emb,norm_emb,norm_emb,norm_emb]
  exact add_le_add (Experiment.nrmA_mul_right_le _ _) (Experiment.nrmA_mul_left_le _ _)

lemma change :
    ‖observe d F.product - observe d G.product‖ ≤
      ‖F.left-G.left‖ * ‖F.right‖ + ‖G.left‖ * ‖F.right-G.right‖ := by
  obtain ⟨n,⟨e₁,e₂,e₃,_,_⟩,h₁,h₂,h₃,_,_⟩ := (F.eventually_fixed.and G.eventually_fixed).exists
  have p : ∀ (A B : Factors d), A.start = B.start → A.size = B.size →
      ‖observe d A.product - observe d B.product‖ ≤
        ‖A.left-B.left‖ * ‖A.right‖ + ‖B.left‖ * ‖A.right-B.right‖ := by
    rintro ⟨a,L,X,Y⟩ ⟨b,m,Z,W⟩ ha hm
    dsimp at ha hm
    subst b m
    exact change_box a X Y Z W
  simpa only [e₁,e₂,e₃,h₁,h₂,h₃] using p (window n F.left F.right) (window n G.left G.right) rfl rfl

lemma strong_change :
    ‖F.product - G.product‖ ≤
      ‖F.left-G.left‖ * ‖F.Y‖ + ‖G.X‖ * ‖F.right-G.right‖ := by
  obtain ⟨n,⟨e₁,e₂,e₃,_,hy⟩,h₁,h₂,h₃,hx,_⟩ := (F.eventually_fixed.and G.eventually_fixed).exists
  have p : ∀ (A B : Factors d), A.start = B.start → A.size = B.size →
      ‖A.product - B.product‖ ≤
        ‖A.left-B.left‖ * ‖A.Y‖ + ‖B.X‖ * ‖A.right-B.right‖ := by
    rintro ⟨a,L,X,Y⟩ ⟨b,m,Z,W⟩ ha hm
    dsimp at ha hm
    subst b m
    exact strong_box a X Y Z W
  have he := p (window n F.left F.right) (window n G.left G.right) rfl rfl
  rw [e₁,e₂,e₃,h₁,h₂,h₃] at he
  exact he.trans (add_le_add (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
    (mul_le_mul_of_nonneg_right hx (norm_nonneg _)))

end Factors

end Kpz.ModeExclusion.Quantum
