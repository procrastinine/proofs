module

public import Monitored.Links
public import Monitored.Flow

/-!
# The wire graph of an ordered program
-/

@[expose] public section
noncomputable section

open Finset Real

namespace Monitored.Row

namespace Cylinder

def tensors : Program → Finset Node
  | [] => ∅
  | .join x y :: p => insert (.gate p.length x y) (tensors p)
  | .keep _ :: p => tensors p

variable {n i k m : ℕ} {p : Program} {v w : Node}

theorem tensor_bounds (hv : v ∈ tensors p) :
    0 < v.time ∧ v.time ≤ p.length := by
  induction p with
  | nil => simp [tensors] at hv
  | cons c p ih =>
    have ht (h : v ∈ tensors p) :=
      And.intro (ih h).1 ((ih h).2.trans (Nat.le_succ _))
    cases c with
    | join x y =>
      rcases mem_insert.mp hv with rfl|h
      · simp [Node.time]
      · exact ht h
    | keep s => exact ht hv

theorem input_absent (p : Program) : .input ∉ tensors p :=
  fun h => (Nat.lt_irrefl 0) (tensor_bounds h).1

theorem output_absent (p : Program) : .output ∉ tensors p :=
  fun h => (Nat.lt_irrefl 0) (tensor_bounds h).1

theorem tensor_count (hn : ℕ) (z : Tape) (hz : ∀ r ∈ z, Allowed hn k m r) :
    (tensors (program hn z)).card = k * z.length := by
  have h (u : List ℕ) (q : Program) :
      (tensors (instructions hn u ++ q)).card = (tensors q).card + u.length := by
    induction u with
    | nil => simp [instructions]
    | cons x u ih =>
      let p := instructions hn u ++ q
      have hd : Node.gate p.length x ((x+1)%hn) ∉ tensors p := by
        intro he
        have hb := (tensor_bounds he).2
        simp [Node.time] at hb
      rw [show instructions hn (x::u) ++ q = Op.join x ((x+1)%hn) :: p from rfl,
        tensors, card_insert_of_notMem hd]
      simp [p, ih, Nat.add_assoc]
  induction z with
  | nil => simp [program,tensors]
  | cons r z ih =>
    obtain ⟨u,s⟩ := r
    obtain ⟨hr,hz⟩ := List.forall_mem_cons.mp hz
    have hu : u.length = k := hr.1.1
    rw [program,h,hu,tensors,ih hz,List.length_cons,Nat.mul_succ]

def vertices (p : Program) := insert Node.input (insert Node.output (tensors p))

theorem in_vertices (h : some v ∈ wire i p) : v ∈ vertices p := by
  rcases List.mem_cons.mp h with he|ht
  · rw [Option.some.inj he]; exact mem_insert_self ..
  clear h
  apply mem_insert_of_mem
  induction p with
  | nil => simp [column] at ht; simp [ht]
  | cons c p ih =>
    cases c with
    | join x y =>
      rw [column] at ht
      rw [tensors,insert_comm]
      split at ht
      · rcases List.mem_cons.mp ht with he|ht
        · rw [Option.some.inj he]; exact mem_insert_self ..
        · exact mem_insert_of_mem (ih ht)
      · exact mem_insert_of_mem (ih ht)
    | keep s =>
      rw [column] at ht
      split at ht
      · exact ih ht
      · exact ih (by simpa using ht)

abbrev Vertex (p : Program) := ↥(vertices p)
abbrev Edge (n : ℕ) (p : Program) := (i : Fin n) × ↥(links (wire i.val p))

def graph (n : ℕ) (p : Program) : Wiring (Vertex p) (Edge n p) where
  a e := ⟨e.2.val.1,in_vertices (link_incident e.2.property).1⟩
  b e := ⟨e.2.val.2,in_vertices (List.mem_of_mem_tail (link_incident e.2.property).2)⟩
  input := ⟨.input,by simp [vertices]⟩
  output := ⟨.output,by simp [vertices]⟩
  distinct h := by cases congrArg Subtype.val h

theorem width_zero (hp : Valid n p) :
    (graph n p).width = 0 ↔ separates n (fun _ => false) p := by
  rw [separates_links hp]
  let G := graph n p
  constructor
  · intro h
    obtain ⟨S,hS,hc⟩ := G.exists_optimal_cut
    rw [h] at hc
    let f := fun v : Node => decide (v ∉ S.image Subtype.val)
    have hf (v : Vertex p) : f v.val = decide (v ∉ S) := by
      simp [f]
    refine ⟨f, (hf G.input).trans (by simp [hS.1]),
      (hf G.output).trans (by simp [hS.2]),fun i hi v w hw => ?_⟩
    let e : Edge n p := ⟨⟨i,hi⟩,⟨(v,w),hw⟩⟩
    change f (G.a e).val = f (G.b e).val
    rw [hf,hf]
    have hm : e ∉ G.cut S := by simp [card_eq_zero.mp hc]
    simpa [Wiring.cut] using hm
  · rintro ⟨g,hi,ho,hg⟩
    let S := univ.filter fun v : Vertex p => g v.val = false
    have hS : G.IsCut S := by simp [Wiring.IsCut,S,G,graph,hi,ho]
    apply Nat.eq_zero_of_le_zero
    refine (G.width_le hS).trans_eq (card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_))
    intro e
    have he : g (G.a e).val = g (G.b e).val :=
      hg e.1.val e.1.isLt _ _ e.2.property
    simp [Wiring.cut, S, he]

theorem width_positive (hn : 2 ≤ n) {z : Tape} (hz : ∀ r ∈ z, Allowed n k m r) :
    0 < (graph n (program n z)).width ↔ spans n (rows z) := by
  rw [Nat.pos_iff_ne_zero, ne_eq, width_zero (valid_program hn hz), separates_iff, spans]

end Cylinder

end Monitored.Row
