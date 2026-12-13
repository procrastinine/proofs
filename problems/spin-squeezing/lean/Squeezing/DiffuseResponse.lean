module

public import Squeezing.DiffusePropagation
public import Squeezing.DiffuseSchur

@[expose] public section

/-!
# How a local disturbance spreads, summed in both directions
-/

noncomputable section
namespace Squeezing.DiffuseSpin
open Filter ChainOperators Exchange Mixed
open scoped Topology InnerProductSpace

variable {N : ℕ} {p : ℝ}

open GraphEnergy SpinTraces HybridCasimir OAT TowerIdentity Velocity GuardHilbert Conjecture
open Ward hiding ad
variable {H A : Op N} {k : ℕ} {J R t : ℝ}

theorem sum_injected {ι κ : Type*} [Fintype ι] [Fintype κ] (f : κ → ℝ)
    (hp : ∀ j, 0 ≤ f j) {g : ι → κ} (hg : Function.Injective g) :
    ∑ i, f (g i) ≤ ∑ j, f j := by
  classical
  rw [← Finset.sum_image (f:=f) (fun _ _ _ _ e => hg e)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hp _

theorem Schur.submatrix {ι κ υ ν : Type*} [Fintype ι] [Fintype κ] [Fintype υ] [Fintype ν]
    {M : ι → κ → ℝ} {C : ℝ} (h : Schur M C) {u : υ → ι} {v : ν → κ}
    (hu : Function.Injective u) (hv : Function.Injective v) :
    Schur (fun i j => M (u i) (v j)) C :=
  ⟨h.positive,fun _ _ => h.nonneg _ _,
    fun i => (sum_injected _ (h.nonneg (u i)) hv).trans (h.row _),
    fun j => (sum_injected _ (fun i => h.nonneg i (v j)) hu).trans (h.column _)⟩

def key (b : Bool) (i : Fin N) : Index N := (i,b)

theorem key_inj (N : ℕ) (b : Bool) : Function.Injective (key (N:=N) b) :=
  fun _ _ h => congrArg Prod.fst h

theorem key_x (i : Fin N) : probe (key true i) = localOp X i := rfl

theorem key_z (i : Fin N) : probe (key false i) = localOp Z i := rfl

def response (H : Op N) (s : ℝ) (i j : Index N) :=
  ‖ad (probe j) (translate H (probe i) s)‖

theorem total_spread (h : H.toLinearMap.IsSymmetric) (a : Expansion H k J R)
    (t : ℝ) (i : Index N) :
    ∑ j, response H t i j ≤ bound k J t := by
  unfold response
  rw [←total_eq]
  exact (le_add_of_nonneg_right (twice_pos _)).trans (spread h a (axis_direction i.2) _ t)

theorem response_symmetry (h : H.toLinearMap.IsSymmetric) (t : ℝ) (i j : Index N) :
    response H t i j = response H (-t) j i := by
  rw [response,response,←pull_norm h,pull,skew,norm_neg,back]

theorem response_schur (h : H.toLinearMap.IsSymmetric) (a : Expansion H k J R) (t : ℝ) :
    Schur (response H t) (bound k J t) := by
  refine ⟨(bound_pos _ _ _).le,fun _ _ => norm_nonneg _,total_spread h a t,?_⟩
  intro j
  simp only [response_symmetry h t]
  simpa only [bound,abs_neg] using total_spread h a (-t) j

def second (H : Op N) (s : ℝ) (i : Index N) (jk : Fin N × Fin N) :=
  ‖ad (localOp X jk.1) (ad (localOp Z jk.2) (translate H (probe i) s))‖

theorem second_schur (h : H.toLinearMap.IsSymmetric) (a : Expansion H k J R) (t : ℝ) :
    Schur (second H t) (2*bound k J t) := by
  have hr := (bound_pos k J t).le
  refine ⟨by positivity,fun _ _ => norm_nonneg _,?_,?_⟩
  · intro i
    let A := translate H (probe i) t
    have hb : twice A ≤ bound k J t :=
      (le_add_of_nonneg_left (total_pos _)).trans (spread h a (axis_direction i.2) _ t)
    rw [twice_eq] at hb
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    refine le_trans ?_ (hb.trans (by linarith))
    refine le_trans ?_ (sum_injected (fun j => ∑ l, ‖ad (probe l) (ad (probe j) A)‖)
      (fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (key_inj N false))
    apply Finset.sum_le_sum
    intro j _
    have ht := sum_injected (fun l => ‖ad (probe l) (ad (probe (key false j)) A)‖)
      (fun _ => norm_nonneg _) (key_inj N true)
    simp only [key_x] at ht
    simp only [second,←key_z]
    exact ht
  intro jk
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((response_schur h a t).column (key false jk.2)) (by norm_num : (0:ℝ) ≤ 2))
  rw [Finset.mul_sum]
  simp only [response,second,key_z]
  exact Finset.sum_le_sum fun i _ => ad_shrink x_axis _ _

end Squeezing.DiffuseSpin
