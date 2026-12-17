import Kpz.ThermalRegister.Rising
import Kpz.ThermalCurrent.VertexChange

/-!
# Commutators before and after tracing one site

A commutator with a vertex operator can be small in two ways.
Before tracing it suffices that the input is independent of the
site. After tracing there is a gain even for arbitrary inputs.
Both estimates are inherited by sums and products, hence by a
polynomial vertex of any fixed degree.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent.Sparse

variable {α ι : Type} [Fintype α] [DecidableEq α] {n d : ℕ}
    {T : ι → Joint α d n} {g ε r q M L D K : ℝ} {i : Fin n} {X Y Z : Joint α d n}

structure Cost (T : ι → Joint α d n) (g ε : ℝ) (i : Fin n) (r M : ℝ)
    (X : Joint α d n) : Prop where
  reg : Growth T g r M X
  scale : 0 ≤ ε
  create : ∀ {D K Y}, Growth T g D K Y → (SU α i).Comm Y →
    Growth T g (D+r) (ε*M*(D+r)*K) (adM X Y)
  erase : ∀ {D K Y}, Growth T g D K Y →
    Growth T g (D+r) (ε*M*(D+r)*K) ((SU α i).ptr (adM X Y))

namespace Cost

lemma mono (h : Cost T g ε i r M X) (hr : r ≤ q) (hm : M ≤ L) :
    Cost T g ε i q L X := by
  have he := h.scale
  have hM := h.reg.nonneg
  have hD := h.reg.radius
  have hL := hM.trans hm
  refine ⟨h.reg.mono hr hm,he,?_,?_⟩
  · intro D K Y hy hf
    have hd := hy.radius
    have hk := hy.nonneg
    exact (h.create hy hf).mono (by gcongr) (by gcongr)
  intro D K Y hy
  have hd := hy.radius
  have hk := hy.nonneg
  exact (h.erase hy).mono (by gcongr) (by gcongr)

lemma smul (h : Cost T g ε i r M X) (z : ℂ) :
    Cost T g ε i r (‖z‖*M) (z • X) := by
  refine ⟨h.reg.smul z,h.scale,?_,?_⟩
  · intro D K Y hy hf
    rw [ad_smul_left]
    exact ((h.create hy hf).smul z).mono le_rfl (le_of_eq (by ring))
  intro D K Y hy
  rw [ad_smul_left,MU.ptr_smul]
  exact ((h.erase hy).smul z).mono le_rfl (le_of_eq (by ring))

lemma add (h : Cost T g ε i r M X) (k : Cost T g ε i r L Z) :
    Cost T g ε i r (M+L) (X+Z) := by
  have had (Y : Joint α d n) : adM (X+Z) Y = adM X Y + adM Z Y := by
    simp only [ad_apply,Matrix.mul_add,Matrix.add_mul]
    abel
  refine ⟨h.reg.add k.reg,h.scale,?_,?_⟩
  · intro D K Y hy hf
    rw [had]
    exact ((h.create hy hf).add (k.create hy hf)).mono le_rfl (le_of_eq (by ring))
  intro D K Y hy
  rw [had,MU.ptr_add]
  exact ((h.erase hy).add (k.erase hy)).mono le_rfl (le_of_eq (by ring))

lemma sub (h : Cost T g ε i r M X) (k : Cost T g ε i r L Z) :
    Cost T g ε i r (M+L) (X-Z) := by
  simpa only [show ‖(-1:ℂ)‖ = 1 by norm_num,one_mul,neg_one_smul,sub_eq_add_neg] using
    h.add (k.smul (-1))

lemma mul (h : Cost T g ε i r M X) (k : Cost T g ε i q L Z) :
    Cost T g ε i (r+q) (2*M*L) (X*Z) := by
  have he := h.scale
  have hM := h.reg.nonneg
  have hL := k.reg.nonneg
  have hr := h.reg.radius
  have hq := k.reg.radius
  refine ⟨(h.reg.mul k.reg).mono le_rfl (by nlinarith),he,?_,?_⟩
  · intro D K Y hy hf
    have hk := hy.nonneg
    have had : adM (X*Z) Y = X*adM Z Y + adM X Y*Z := by
      simp only [ad_apply,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]; abel
    rw [had]
    have h₁ := (h.reg.mul (k.create hy hf)).mono (le_of_eq
      (show r+(D+q) = D+(r+q) by ring)) le_rfl
    have h₂ := ((h.create hy hf).mul k.reg).mono (le_of_eq
      (show D+r+q = D+(r+q) by ring)) le_rfl
    refine (h₁.add h₂).mono le_rfl ?_
    rw [show ε*(2*M*L)*(D+(r+q))*K =
      M*(ε*L*(D+(r+q))*K)+(ε*M*(D+(r+q))*K)*L by ring]
    gcongr <;> linarith
  intro D K Y hy
  have had : adM (X*Z) Y = adM X (Z*Y) + adM Z (Y*X) := by
    simp only [ad_apply,Matrix.mul_assoc]; abel
  rw [had,MU.ptr_add]
  have h₁ := h.erase (k.reg.mul hy)
  have h₂ := k.erase (hy.mul h.reg)
  rw [show q+D+r = D+(r+q) by ring] at h₁
  rw [show D+r+q = D+(r+q) by ring] at h₂
  exact (h₁.add h₂).mono le_rfl (le_of_eq (by ring))

lemma zero (T : ι → Joint α d n) (hg : 0 ≤ g) (he : 0 ≤ ε) (i : Fin n) (hr : 0 ≤ r) :
    Cost T g ε i r 0 0 := by
  refine ⟨Growth.constant _ hg hr norm_zero.le (fun _ => Commute.zero_right _),he,?_,?_⟩
  · intro D K Y hy _
    simp only [ad_apply,sub_zero,mul_zero,zero_mul]
    exact Growth.constant _ hg (add_nonneg hy.radius hr) norm_zero.le (fun _ => Commute.zero_right _)
  intro D K Y hy
  simp only [ad_apply,sub_zero,MU.ptr_zero,mul_zero,zero_mul]
  exact Growth.constant _ hg (add_nonneg hy.radius hr) norm_zero.le (fun _ => Commute.zero_right _)

lemma sum {κ : Type} {f : κ → Joint α d n} {u : κ → ℝ} {s : Finset κ}
    (hg : 0 ≤ g) (he : 0 ≤ ε) (hr : 0 ≤ r)
    (hf : ∀ j ∈ s, Cost T g ε i r (u j) (f j)) :
    Cost T g ε i r (∑ j ∈ s, u j) (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]; exact zero _ hg he _ hr
  | @insert j s hj ih =>
    rw [sum_insert hj,sum_insert hj]
    exact (hf j (mem_insert_self ..)).add (ih (fun l hl => hf _ (mem_insert_of_mem hl)))

lemma one [NeZero d] [Nonempty α] (T : ι → Joint α d n) (hg : 0 ≤ g)
    (he : 0 ≤ ε) (i : Fin n) (hr : 0 ≤ r) :
    Cost T g ε i r 1 1 := by
  refine ⟨Growth.constant _ hg hr norm_one.le (fun _ => Commute.one_right _),he,?_,?_⟩
  · intro D K Y hy _
    have hd := hy.radius
    have hk := hy.nonneg
    rw [ad_apply,Matrix.one_mul,Matrix.mul_one,sub_self]
    exact Growth.constant _ hg (by positivity) ((norm_zero).trans_le (by positivity))
      (fun _ => Commute.zero_right _)
  intro D K Y hy
  have hd := hy.radius
  have hk := hy.nonneg
  rw [ad_apply,Matrix.one_mul,Matrix.mul_one,sub_self,MU.ptr_zero]
  exact Growth.constant _ hg (by positivity) (norm_zero.trans_le (by positivity))
    (fun _ => Commute.zero_right _)

end Cost
end Kpz.ThermalCurrent.Sparse

