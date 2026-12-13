module

public import Quench.FK.Twist
public import Quench.FK.Order
public import Quench.FK.Magnetization

/-!
# Two real spin insertions under a free permutation action

Suppose every permissible loop transport either fixes all colours or
fixes none. Exactly the configurations with trivial holonomy then
survive. Conditional on survival, different components have independent
uniform colours. On a single component a centre-to-centre correlation
is bounded above by its value without transport.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK

open Potts

variable {C V E : Type*} {ends : E → V × V} {g : E → Equiv.Perm C}
  {ω η : Finset E} {x y : V}

namespace Walk

def FreeLoops (ends : E → V × V) (g : E → Equiv.Perm C) : Prop :=
  ∀ {ω : Finset E} {x : V} {p : Equiv.Perm C}, Walk ends g ω x x p → ∀ c, p c = c → p = 1

def Flat (ends : E → V × V) (g : E → Equiv.Perm C) (ω : Finset E) : Prop :=
  ∀ {x : V} {p : Equiv.Perm C}, Walk ends g ω x x p → p = 1

def survives (ends : E → V × V) (g : E → Equiv.Perm C) (ω : Finset E) : ℝ :=
  if Flat ends g ω then 1 else 0

theorem survives_anti (ends : E → V × V) (g : E → Equiv.Perm C) :
    Antitone (survives ends g) := by
  intro a b hab
  have h : Flat ends g b → Flat ends g a := fun hb _ _ hp => hb (hp.mono hab)
  unfold survives
  split_ifs <;> simp_all

theorem compatible_flat (h : FreeLoops ends g) {f : V → C} (hf : compatible ends g ω f) :
    Flat ends g ω :=
  fun {_ _} hp => h hp _ (hp.apply hf).symm

theorem walk_commutes {u p : Equiv.Perm C} (h : ∀ e, Commute (g e) u)
    (hp : Walk ends g ω x y p) : Commute p u := by
  induction hp with
  | edge _ => exact h _
  | refl _ => exact Commute.one_left _
  | symm _ ih => exact ih.inv_left
  | trans _ _ ih ik => exact ih.mul_left ik

theorem free_of_transitive {u : Equiv.Perm C} (h : ∀ e, Commute (g e) u)
    (ht : ∀ a b : C, ∃ i : ℕ, (u^i) a = b) :
    FreeLoops ends g := by
  intro ω x p hp a ha
  have hc := walk_commutes h hp
  ext b
  obtain ⟨i,rfl⟩ := ht a b
  have he := congrArg (fun q : Equiv.Perm C => q a) (hc.pow_right i).eq
  simpa [ha] using he

variable [Fintype V] [DecidableEq V] [Fintype C]

theorem free_sum (h : FreeLoops ends g) (ω : Finset E) (F : (V → C) → ℝ) :
    total ends g ω F = survives ends g ω *
      colourSum (links ends ω) (fun c => F (fun x => along ends g ω x (c x))) := by
  unfold survives
  split
  · rename_i hf
    rw [one_mul,total_eq,colour_quotient]
    refine sum_congr rfl fun a _ => ?_
    have h₁ (k : Quotient (links ends ω)) : fixed ends g ω k (a k) := by
      intro p hp
      rw [hf hp,one_smul]
    rw [ite_eq_left h₁]
    rfl
  rename_i hf
  rw [zero_mul,total]
  exact sum_eq_zero fun c _ => ite_eq_right fun hc => hf (compatible_flat h hc)

theorem free_partition (h : FreeLoops ends g) (ω : Finset E) :
    total ends g ω (fun _ : V → C => 1) =
      survives ends g ω * q C ^ components (links ends ω) := by
  rw [free_sum h,colour_count]

omit [Fintype V] [DecidableEq V] in
theorem permuted_inner (p r : Equiv.Perm C) (f : C → ℝ) :
    ∑ c, f (p c) * f (r c) ≤ ∑ c, f c * f c := by
  have h : ∑ c, f (p c)*f (r c) ≤ ∑ c, (f (p c)*f (p c) + f (r c)*f (r c))/2 :=
    sum_le_sum fun c _ => by nlinarith [sq_nonneg (f (p c)-f (r c))]
  simp only [div_eq_mul_inv,← sum_mul] at h
  rw [sum_add_distrib,Equiv.sum_comp p (fun c => f c*f c),
    Equiv.sum_comp r (fun c => f c*f c)] at h
  linarith

theorem free_pair [Nonempty C] (h : FreeLoops ends g) (ω : Finset E)
    (x y : V) {f : C → ℝ} (hf : ∑ c, f c = 0) :
    total ends g ω (fun a => f (a x)*f (a y)) ≤
      survives ends g ω * (q C ^ components (links ends ω) *
      (((∑ c, f c * f c) / q C) * linked (links ends ω) (x,y))) := by
  rw [free_sum h,← colour_mean_eq,colour_pair _ x y
    (fun c => f (along ends g ω x c)) (fun c => f (along ends g ω y c))
    ((Equiv.sum_comp _ f).trans hf)]
  have h₁ : 0 ≤ survives ends g ω := by unfold survives;split <;> simp
  have h₂ : 0 ≤ linked (links ends ω) (x,y) := by unfold linked;split <;> simp
  have h₃ : 0 ≤ q C := Nat.cast_nonneg _
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (permuted_inner _ _ _) h₃) h₂)
    (pow_nonneg h₃ _)) h₁

end Walk

namespace Model

variable [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  (P : Model V E) (T : Finset E)

theorem free_seam_partition (h : Walk.FreeLoops P.ends g) (hq : P.q = Potts.q C) :
    P.twistTotal g T (fun _ : V → C => 1) =
      P.total ⊥ T (Walk.survives P.ends g) := by
  rw [twist_total,total]
  refine sum_congr rfl fun ω _ => ?_
  rw [Walk.free_partition h,weight,hq,bot_sup_eq]
  ring

theorem free_seam_pair [DecidableEq E] [Nonempty C] (h : Walk.FreeLoops P.ends g)
    (hq : P.q = Potts.q C) (x y : V) {f : C → ℝ} (hf : ∑ c, f c = 0) :
    P.twistTotal g T (fun c => f (c x) * f (c y)) ≤
      P.twistTotal g T (fun _ : V → C => 1) * spinVariance f * P.prob ⊥ T (x,y) := by
  let F := Walk.survives P.ends g
  let G := P.connect ⊥ (x,y)
  have hv : 0 ≤ spinVariance f :=
    div_nonneg (sum_nonneg fun c _ => mul_self_nonneg _) (Nat.cast_nonneg _)
  have h₁ : P.twistTotal g T (fun c => f (c x)*f (c y)) ≤
      spinVariance f * P.total ⊥ T (fun ω => F ω * G ω) := by
    rw [twist_total,total,Finset.mul_sum]
    refine sum_le_sum fun ω _ => ?_
    refine (mul_le_mul_of_nonneg_left (Walk.free_pair h ω x y hf)
      (show 0 ≤ P.openProd ω from prod_nonneg fun e _ => P.nonneg _)).trans_eq ?_
    simp only [weight,hq,F,G,connect,bot_sup_eq,spinVariance]
    ring
  have h₂ : P.mean ⊥ T (fun ω => F ω * G ω) ≤ P.mean ⊥ T F * P.mean ⊥ T G := by
    have he := P.association T ⊥ (f := fun ω => (-1)*F ω)
      (fun _ _ ha => mul_le_mul_of_nonpos_left (Walk.survives_anti _ _ ha) (by norm_num))
      (P.connect_mono ⊥ (x,y))
    simp only [mul_assoc,mean_mul] at he
    exact (neg_le_neg_iff.mp (by simpa [G] using he))
  rw [P.free_seam_partition T h hq,prob]
  refine h₁.trans ?_
  rw [← P.Z_mean,← P.Z_mean]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h₂ (P.Z_pos _ _).le) hv).trans_eq (by unfold F G;ring)

end Model

end Quench.FK
