import Kpz.Profile.LimitOneRow

/-!
# Transport through an ordered stack of rows

A charge on the first register is transferred across the cut and
then acted on by each subsequent row. Charges on later registers
commute with the earlier row matrices. This gives the transported
charge for an arbitrary list by a recursion on its first row.
-/
noncomputable section

open Filter Topology Matrix Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Gate Kpz.Setting
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Cut

variable {α β : Type} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] {d : ℕ} [NeZero d]


variable {q : Matrix (Fin d) (Fin d) ℂ}
  {T T' : Hs d →L[ℂ] Hs d} {b b' : Hs d}
  {Q Q' : Matrix α α ℂ} {U V : Family α d}

private lemma combine_auxiliary (A B C D : Matrix α α ℂ)
    (h : Aᴴ * A = 1) (hc : Commute A D) :
    (A * B)ᴴ * (C+D) * (A*B) = Bᴴ * (Aᴴ * C * A) * B + Bᴴ * D * B := by
  have hm : Aᴴ * D * A = D := by
    rw [Matrix.mul_assoc,← hc.eq,← Matrix.mul_assoc,h,Matrix.one_mul]
  rw [conjTranspose_mul, Matrix.mul_add, Matrix.add_mul]
  conv_rhs => rhs; rw [← hm]
  simp only [Matrix.mul_assoc]

lemma Boundary.compose (h : Boundary q T b Q U) (h' : Boundary q T' b' Q' V)
    (hc : ∀ n, Commute (U n) (auxHom α (Cfg d n) Q')) :
    Boundary q (T' ∘L T) (T' b + b') (Q + Q') (fun n => U n * V n) := by
  refine ⟨?_,?_,?_,fun x hx => h'.maps_centered _ (h.maps_centered _ hx),?_,?_,?_,?_⟩
  · intro n
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (U n)ᴴ,h.unit,
      Matrix.one_mul,h'.unit]
  · rw [conjTranspose_add,h.herm,h'.herm]
  · exact Submodule.add_mem _ (h'.maps_centered _ h.centered) h'.centered
  · intro v
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,h.shift,h'.shift]
  · have he := congrArg T' h.balance
    rw [map_sub,map_sub,h'.shift] at he
    rw [ContinuousLinearMap.comp_apply,map_add]
    rw [show qv q 0 - T' (T (qv q 0)) =
      (qv q 0 - T' (qv q 0)) + (T' (qv q 0) - T' (T (qv q 0))) by abel,
      h'.balance,he]
    abel
  · have ha := h.charge.conj (U := V) (fun n => mul_eq_one_comm.mp (h'.unit n))
      (h'.site _ h.charge.support)
    have he (n : ℕ) :
        (U n * V n)ᴴ * auxHom α (Cfg d n) (Q+Q') * (U n * V n) =
          (V n)ᴴ * ((U n)ᴴ * auxHom α (Cfg d n) Q * U n) * V n +
            (V n)ᴴ * auxHom α (Cfg d n) Q' * V n := by
      rw [map_add]
      exact combine_auxiliary _ _ _ _ (h.unit n) (hc n)
    simp_rw [he]
    exact ha.add h'.charge
  · intro x hx
    have he := (h.site x hx).conj (U := V) (fun n => mul_eq_one_comm.mp (h'.unit n))
      (h'.site _ (h.site x hx).support)
    simp only [conjTranspose_mul,Matrix.mul_assoc,ContinuousLinearMap.comp_apply] at he ⊢
    exact he

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  (F : α → Hs d →L[ℂ] Hs d) (B : α → Hs d)

/-- The tracial composition has the opposite order to the matrix product. -/
def applyRows : List α → Hs d →L[ℂ] Hs d
  | [] => ContinuousLinearMap.id ℂ _
  | i :: L => applyRows L ∘L F i

def transferred : List α → Hs d
  | [] => 0
  | i :: L => applyRows F L (B i) + transferred L

lemma empty_boundary :
    Boundary q (ContinuousLinearMap.id ℂ _) 0 (0 : Matrix ι ι ℂ) (fun _ => 1) := by
  refine ⟨by simp,by simp,Submodule.zero_mem _,fun _ h => h,fun _ => rfl,
    by simp,?_,?_⟩
  · simpa only [map_zero,Matrix.mul_zero,Matrix.zero_mul] using
      (zero_approaches (α := ι) (d := d))
  · intro v hv
    refine ⟨hv,?_⟩
    simp only [conjTranspose_one,Matrix.one_mul,Matrix.mul_one,ContinuousLinearMap.id_apply,
      sub_self,normalizedHS,hn,map_zero,norm_zero,zero_div]
    exact tendsto_const_nhds

variable (A : α → Matrix ι ι ℂ) (W : α → Family ι d)

omit [DecidableEq α] [Fintype α] in
theorem list_boundary (h : ∀ i, Boundary q (F i) (B i) (A i) (W i))
    (hc : ∀ i j, i ≠ j → ∀ n, Commute (W i n) (auxHom ι (Cfg d n) (A j)))
    {L : List α} (hl : L.Nodup) :
    Boundary q (applyRows F L) (transferred F B L) (L.map A).sum
      (fun n => (L.map fun i => W i n).prod) := by
  induction L with
  | nil => exact empty_boundary
  | cons i L ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp hl
    apply (h i).compose (ih ht)
    intro n
    suffices hcomm : ∀ M : List α, i ∉ M →
        Commute (W i n) (auxHom ι (Cfg d n) (M.map A).sum) from hcomm L hi
    intro M
    induction M with
    | nil => intro; simp only [List.map_nil,List.sum_nil,map_zero]; exact Commute.zero_right _
    | cons j M ih =>
      intro hj
      have hij : i ≠ j := fun e => hj (List.mem_cons.mpr (.inl e))
      rw [List.map_cons,List.sum_cons,map_add]
      exact (hc i j hij n).add_right (ih (fun hm => hj (List.mem_cons.mpr (.inr hm))))

end Kpz.Profile.Cut
