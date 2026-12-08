import Kpz.Singlet.Chain
import Kpz.Singlet.Evolve

/-! Recolouring symmetries of the Temperley--Lieb chain (lem:path-action (ii)).

An automorphism of the tree that fixes the root acts on the walks from the root, hence on the
configurations of the chain; the Temperley--Lieb generators are invariant, since they only see
whether two consecutive steps of the walk return to the same vertex. Here this is proved for the
automorphisms that permute the colours of all edges below selected vertices of a given depth
(`recStack` on vertices, `recol` on configurations). In particular the transition weights of the
dynamics are invariant (`tw_recol`). -/

noncomputable section
open Matrix

namespace Kpz.Singlet

variable {d L : ℕ}

/-- The Hamiltonian of the Temperley--Lieb chain. -/
def tlH (d L : ℕ) : Op d L := ∑ l ∈ Finset.range L, bond l

theorem hamiltonian_one_eq : hamiltonian (1 : Matrix (Fin d) (Fin d) ℂ) L = tlH d L :=
  hamiltonian_one

theorem tlH_conjTranspose : (tlH d L)ᴴ = tlH d L := by
  unfold tlH
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun l _ => bond_conjTranspose l

section Recol

variable (lev : ℕ) (C : List (Fin d) → Prop) [DecidablePred C] (π : Equiv.Perm (Fin d))

/-- The action of the recolouring automorphism on configurations: the letter read at each step is
the colour of the image of the edge crossed at that step. -/
def recol (w : Config d L) : Config d L := fun i => recLetter lev C π (stk w i.val) (w i)

theorem recStack_nil : recStack lev C π [] = [] := by
  unfold recStack; split_ifs <;> simp

variable {C π}

/-- The walk of the recoloured configuration is the image of the walk. -/
theorem stk_recol (hC : ∀ c, C c → ∀ x, c.getLast? = some x → π x = x) (w : Config d L) (l : ℕ) :
    stk (recol lev C π w) l = recStack lev C π (stk w l) := by
  induction l with
  | zero => rw [stk_zero, stk_zero, recStack_nil]
  | succ l ih =>
    by_cases h : l < L
    · rw [stk_succ _ h, stk_succ _ h, ih, recStack_push lev C π hC]
      rfl
    · rw [stk_succ_of_ge _ (by omega), stk_succ_of_ge _ (by omega), ih]

omit [DecidablePred C] in
theorem hC_symm (hC : ∀ c, C c → ∀ x, c.getLast? = some x → π x = x) :
    ∀ c, C c → ∀ x, c.getLast? = some x → π.symm x = x := fun c hc x hx => by
  rw [Equiv.symm_apply_eq]; exact (hC c hc x hx).symm

theorem recol_symm (hC : ∀ c, C c → ∀ x, c.getLast? = some x → π x = x) (w : Config d L) :
    recol lev C π.symm (recol lev C π w) = w := by
  funext i
  show recLetter lev C π.symm (stk (recol lev C π w) i.val) (recol lev C π w i) = w i
  rw [stk_recol lev hC]
  have hp : push (recStack lev C π (stk w i.val)) (recol lev C π w i) =
      recStack lev C π (push (stk w i.val) (w i)) := (recStack_push lev C π hC _ _).symm
  rw [recLetter, hp]
  simp only [inReg_recStack]
  show (if InReg lev C (stk w i.val) ∧ InReg lev C (push (stk w i.val) (w i)) then
    π.symm (recLetter lev C π (stk w i.val) (w i)) else recLetter lev C π (stk w i.val) (w i)) = w i
  unfold recLetter
  split_ifs with h <;> simp

/-- The recolouring as a bijection of the configurations. -/
def recolEquiv (hC : ∀ c, C c → ∀ x, c.getLast? = some x → π x = x) :
    Equiv.Perm (Config d L) where
  toFun := recol lev C π
  invFun := recol lev C π.symm
  left_inv := recol_symm lev hC
  right_inv := fun w => by
    have := recol_symm lev (hC_symm hC) w
    rwa [Equiv.symm_symm] at this

@[simp] theorem recolEquiv_apply (hC : ∀ c, C c → ∀ x, c.getLast? = some x → π x = x)
    (w : Config d L) : recolEquiv lev hC w = recol lev C π w := rfl

theorem recol_pair (w : Config d L) {l : ℕ} (h : l + 1 < L)
    (h1 : w ⟨l, by omega⟩ = w ⟨l + 1, h⟩) :
    recol lev C π w ⟨l, by omega⟩ = recol lev C π w ⟨l + 1, h⟩ := by
  show recLetter lev C π (stk w l) (w ⟨l, _⟩) = recLetter lev C π (stk w (l + 1)) (w ⟨l + 1, h⟩)
  rw [stk_succ w (by omega : l < L), ← h1]
  unfold recLetter
  rw [push_push (reduced_stk w l)]
  exact if_congr and_comm rfl rfl

theorem tl_recol_imp {l : ℕ} (h : l + 1 < L) {w w' : Config d L}
    (h1 : w ⟨l, by omega⟩ = w ⟨l + 1, h⟩) (h2 : w' ⟨l, by omega⟩ = w' ⟨l + 1, h⟩)
    (h3 : AgreeOff w w' ⟨l, by omega⟩ ⟨l + 1, h⟩) :
    recol lev C π w ⟨l, by omega⟩ = recol lev C π w ⟨l + 1, h⟩ ∧
      recol lev C π w' ⟨l, by omega⟩ = recol lev C π w' ⟨l + 1, h⟩ ∧
      AgreeOff (recol lev C π w) (recol lev C π w') ⟨l, by omega⟩ ⟨l + 1, h⟩ := by
  refine ⟨recol_pair lev w h h1, recol_pair lev w' h h2, fun k hk1 hk2 => ?_⟩
  show recLetter lev C π (stk w k.val) (w k) = recLetter lev C π (stk w' k.val) (w' k)
  rw [stk_eq_of_tl h h1 h2 h3 (m := k.val) (fun e => hk2 (Fin.ext e)), h3 k hk1 hk2]

/-- The Temperley--Lieb generators are invariant under recolouring. -/
theorem tl_recol (hC : ∀ c, C c → ∀ x, c.getLast? = some x → π x = x) {l : ℕ} (h : l + 1 < L)
    (w w' : Config d L) :
    (tl ⟨l, by omega⟩ ⟨l + 1, h⟩ : Op d L) (recol lev C π w) (recol lev C π w') =
      tl ⟨l, by omega⟩ ⟨l + 1, h⟩ w w' := by
  rw [tl_apply, tl_apply]
  refine if_congr ⟨fun hh => ?_, fun hh => tl_recol_imp lev h hh.1 hh.2.1 hh.2.2⟩ rfl rfl
  have := tl_recol_imp lev (C := C) (π := π.symm) h hh.1 hh.2.1 hh.2.2
  rwa [recol_symm lev hC, recol_symm lev hC] at this

theorem bond_submatrix (hC : ∀ c, C c → ∀ x, c.getLast? = some x → π x = x) (l : ℕ) :
    (bond l : Op d L).submatrix (recolEquiv lev hC) (recolEquiv lev hC) = bond l := by
  ext w w'
  rw [submatrix_apply]
  by_cases h : l + 1 < L
  · rw [bond_of_lt h]; exact tl_recol lev hC h w w'
  · rw [bond_of_ge (by omega)]; rfl

theorem tlH_submatrix (hC : ∀ c, C c → ∀ x, c.getLast? = some x → π x = x) :
    (tlH d L).submatrix (recolEquiv lev hC) (recolEquiv lev hC) = tlH d L := by
  unfold tlH
  ext w w'
  simp only [submatrix_apply, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun l _ => by
    rw [← submatrix_apply (bond l) (recolEquiv lev hC) (recolEquiv lev hC), bond_submatrix]

/-- The transition weights of the Temperley--Lieb dynamics are invariant under recolouring. -/
theorem tw_recol (hC : ∀ c, C c → ∀ x, c.getLast? = some x → π x = x) (t : ℝ)
    (w w' : Config d L) :
    tw (tlH d L) t (recol lev C π w) (recol lev C π w') = tw (tlH d L) t w w' :=
  tw_perm (recolEquiv lev hC) (tlH_submatrix lev hC) t w w'

end Recol

/-! ### The two families of recolourings used in the colour statistics -/

/-- The vertices whose last edge has a colour different from `a` and `b`. -/
def Cab (a b : Fin d) (c : List (Fin d)) : Prop := c.getLast? ≠ some a ∧ c.getLast? ≠ some b

instance (a b : Fin d) : DecidablePred (Cab a b) := fun c => by unfold Cab; infer_instance

theorem hCab (a b : Fin d) :
    ∀ c, Cab a b c → ∀ x, c.getLast? = some x → Equiv.swap a b x = x := fun _ hc _ hx =>
  Equiv.swap_apply_of_ne_of_ne (fun e => hc.1 (e ▸ hx)) (fun e => hc.2 (e ▸ hx))

/-- The root. -/
def Cnil (c : List (Fin d)) : Prop := c = []

instance : DecidablePred (Cnil (d := d)) := fun c => by unfold Cnil; infer_instance

theorem hCnil (π : Equiv.Perm (Fin d)) :
    ∀ c, Cnil c → ∀ x, c.getLast? = some x → π x = x := fun c hc _ hx => by
  rw [show c = [] from hc] at hx; simp at hx

/-- Exchange of the colours `a`, `b` on all edges below the vertices of depth `s + 1` whose last
edge has another colour. -/
def swapRecol (s : ℕ) (a b : Fin d) : Equiv.Perm (Config d L) := recolEquiv (s + 1) (hCab a b)

/-- The global recolouring by a permutation of the colours. -/
def globRecol (π : Equiv.Perm (Fin d)) : Equiv.Perm (Config d L) := recolEquiv 0 (hCnil π)

theorem stk_swapRecol (s : ℕ) (a b : Fin d) (w : Config d L) (l : ℕ) :
    stk (swapRecol s a b w) l = recStack (s + 1) (Cab a b) (Equiv.swap a b) (stk w l) :=
  stk_recol (s + 1) (hCab a b) w l

theorem recStack_zero (π : Equiv.Perm (Fin d)) (v : List (Fin d)) :
    recStack 0 Cnil π v = v.map π := by
  rw [recStack_of_inReg 0 Cnil π ⟨Nat.zero_le _, by simp [Cnil]⟩]
  simp

theorem stk_globRecol (π : Equiv.Perm (Fin d)) (w : Config d L) (l : ℕ) :
    stk (globRecol π w) l = (stk w l).map π := by
  rw [← recStack_zero]; exact stk_recol 0 (hCnil π) w l

theorem length_stk_swapRecol (s : ℕ) (a b : Fin d) (w : Config d L) (l : ℕ) :
    (stk (swapRecol s a b w) l).length = (stk w l).length := by
  rw [stk_swapRecol, length_recStack]

theorem length_stk_globRecol (π : Equiv.Perm (Fin d)) (w : Config d L) (l : ℕ) :
    (stk (globRecol π w) l).length = (stk w l).length := by
  rw [stk_globRecol, List.length_map]

theorem take_stk_swapRecol (s : ℕ) (a b : Fin d) (w : Config d L) (l : ℕ) :
    (stk (swapRecol s a b w) l).take (s + 1) = (stk w l).take (s + 1) := by
  rw [stk_swapRecol, take_recStack]

theorem getLast?_take_succ {v : List (Fin d)} {s : ℕ} (h : s < v.length) :
    (v.take (s + 1)).getLast? = v[s]? := by
  rw [List.getLast?_eq_getElem?, List.length_take, min_eq_left (by omega), Nat.add_sub_cancel,
    List.getElem?_take, ite_eq_left (Nat.lt_succ_self s)]

/-- Below a vertex of depth `s + 1` whose last edge has a colour different from `a`, `b`, the
next colour is exchanged. -/
theorem getElem?_recStack_swap {v : List (Fin d)} {s : ℕ} {a b : Fin d} (h : s + 1 < v.length)
    (ha : v[s]? ≠ some a) (hb : v[s]? ≠ some b) :
    (recStack (s + 1) (Cab a b) (Equiv.swap a b) v)[s + 1]? =
      (v[s + 1]?).map (Equiv.swap a b) := by
  rw [getElem?_recStack, ite_eq_left]
  refine ⟨⟨by omega, ?_⟩, le_rfl⟩
  unfold Cab
  rw [getLast?_take_succ (by omega)]
  exact ⟨ha, hb⟩

theorem tw_swapRecol (s : ℕ) (a b : Fin d) (t : ℝ) (w w' : Config d L) :
    tw (tlH d L) t (swapRecol s a b w) (swapRecol s a b w') = tw (tlH d L) t w w' :=
  tw_recol (s + 1) (hCab a b) t w w'

theorem tw_globRecol (π : Equiv.Perm (Fin d)) (t : ℝ) (w w' : Config d L) :
    tw (tlH d L) t (globRecol π w) (globRecol π w') = tw (tlH d L) t w w' :=
  tw_recol 0 (hCnil π) t w w'

end Kpz.Singlet
