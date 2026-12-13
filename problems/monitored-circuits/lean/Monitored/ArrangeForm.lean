module

public import Monitored.Arrange

/-!
# Frequency and energy bounds on the chosen pairs
-/

@[expose] public section
noncomputable section

open Finset Matrix
open scoped Kronecker

namespace Monitored.Exclusion

variable {I E α : Type*} [DecidableEq I] (A : E → Bool → I)

variable [Fintype E] [Fintype I] [Fintype α] [DecidableEq α]
variable {x : Bonds.Sample E} {σ : Layout α I} {L : {e // kept A x e} ↪ α}

def selected (J : Finset I) (a : Bits I) := J.filter fun i => a i

omit [Fintype I] [Fintype α] [DecidableEq α] in
theorem selected_le (h : ∀ e, A e false ≠ A e true)
    (hm : ∀ e b, σ (L e,b) = A e.val b) (J : Finset I) (a : Bits I) :
    total (ends A) (selected J a) x / 2 ≤ degree (univ.map L) touched (pack σ a) := by
  rw [← hits_eq,hits]
  let w := half (ends A) (selected J a)
  have hw (e : {e // kept A x e}) :
      w e.val ≤ if touched (pack σ a (L e)) then 1 else 0 := by
    split
    · exact half_le _ (ends_card A h) _ _
    · rename_i ht
      simp [touched,pack_val,hm] at ht
      have hz : w e.val = 0 := by
        unfold w half
        rw [sum_eq_zero,zero_div]
        intro i hi
        have hi' := (mem_filter.mp hi).2
        apply flag_false
        intro he
        simp only [ends,mem_insert,mem_singleton] at he
        rcases he with rfl|rfl <;> simp_all
      exact hz.le
  have he : (∑ i, w i * active (touch (ends A)) x i) =
      ∑ e : {e // kept A x e}, w e.val := by
    rw [kept_sum]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [he]
  apply (sum_le_sum (s := univ) fun e _ => hw e).trans
  rw [degree,← sum_boole,sum_map]

def charge (x : Bonds.Sample E) (g : Bits I → ℝ) :=
  ∑ e, active (touch (ends A)) x e * price g (A e false) (A e true)

theorem charge_eq (hm : ∀ e b, σ (L e,b) = A e.val b) (g : Bits I → ℝ) :
    charge A x g = ∑ i ∈ univ.map L, loss i (g ∘ (pack σ).symm) := by
  rw [sum_map]
  have he := kept_sum A x (fun e => price g (A e false) (A e true))
  rw [charge,← he]
  exact sum_congr rfl fun e _ => by rw [← packing_price,start,finish,hm,hm]

def Rpartial (A : E → Bool → I) (J : Finset I) (x : Bonds.Sample E) (g : Bits I → ℝ) (r : ℝ) :=
  ∑ a, fourier g a ^ 2 / (1+r * (total (ends A) (selected J a) x / 2))

theorem partial_bound (h : ∀ e, A e false ≠ A e true)
    (hm : ∀ e b, σ (L e,b) = A e.val b) (J : Finset I) (f : Bits I → ℝ)
    {r : ℝ} (hr : 0 ≤ r) :
    freshR (univ.map L) (f ∘ (pack σ).symm) r ≤ Rpartial A J x f r := by
  rw [freshR, Rpartial,← (pack σ).sum_comp]
  refine sum_le_sum fun a _ => ?_
  have hn : 0 ≤ total (ends A) (selected J a) x :=
    sum_nonneg fun _ _ => flag_nonneg _
  rw [← packing_fourier]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (add_le_add_right (mul_le_mul_of_nonneg_left (selected_le A h hm _ _) hr) 1)

/-- The patch may depend on the locations of the other pairs. -/
def Tests (α : Type*) (f : Bits I → ℝ) (m : ℕ) :=
  ∀ (e : E) (σ : Layout α I) (i : α), (∀ b, σ (i,b) = A e b) →
    HasPatch (f ∘ (pack σ).symm) i m

theorem bound_sample (h : ∀ e, A e false ≠ A e true) (x : Bonds.Sample E)
    (hn : Fintype.card α * 2 = Fintype.card I) {f : Bits I → ℝ} (hf : YesNo f)
    {m : ℕ} (hT : Tests A α f m) (J : Finset I) (g : Bits I → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (c : ℝ) :
    2 * pairing (f - fun _ => c) g - pairing g g - t * charge A x g ≤
      2 * Rpartial A J x (f - fun _ => c) (slow m*t/4) := by
  obtain ⟨σ,L,hσ⟩ := arrange A h x hn
  rw [packing_inner σ,packing_inner σ,charge_eq A hσ]
  have hm : ∀ i ∈ univ.map L, HasPatch (f ∘ (pack σ).symm) i m := by
    intro i hi
    obtain ⟨e,_,rfl⟩ := mem_map.mp hi
    exact hT e.val σ (L e) (hσ e)
  let a := (pack σ).symm
  let F := f - fun _ => c
  have hf' : YesNo (f ∘ a) := fun i => hf (a i)
  have he : (f ∘ a) - (fun _ => c) = F ∘ a := by ext; rfl
  have hcmp := match_resolvent hf' hm ht ht' c
  rw [he] at hcmp
  have hr : 0 ≤ slow m*t/4 := div_nonneg (mul_nonneg (slow_pos _).le ht) (by norm_num)
  have hb := partial_bound A h hσ J F hr
  exact (variational (univ.map L) (F ∘ a) (g ∘ a) ht).trans
    (hcmp.trans (mul_le_mul_of_nonneg_left hb (by norm_num)))

end Monitored.Exclusion
