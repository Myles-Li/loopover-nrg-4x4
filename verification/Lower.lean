-- SPDX-License-Identifier: MIT
import Proof
namespace NRG
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

-- Only equality of keys for equal boards is needed in a separation proof.
-- This representation keeps the grip and all fifteen non-grip labels.
structure V where
  y : Nat
  x : Nat
  p1 : Nat
  p2 : Nat
  p3 : Nat
  p4 : Nat
  p5 : Nat
  p6 : Nat
  p7 : Nat
  p8 : Nat
  p9 : Nat
  p10 : Nat
  p11 : Nat
  p12 : Nat
  p13 : Nat
  p14 : Nat
  p15 : Nat
def observe (a : B) : V :=
  ⟨a.grip.1.val,a.grip.2.val,a.cells (0,1),a.cells (0,2),a.cells (0,3),a.cells (1,0),a.cells (1,1),a.cells (1,2),a.cells (1,3),a.cells (2,0),a.cells (2,1),a.cells (2,2),a.cells (2,3),a.cells (3,0),a.cells (3,1),a.cells (3,2),a.cells (3,3)⟩
def view (a : B) := observe (center a)
def shiftV (v : V) (m : M) : V :=
  if m.1 then
    if m.2 then ⟨((v.y + 3) % 4), (v.x), v.p13, v.p14, v.p15, v.p4, v.p1, v.p2, v.p3, v.p8, v.p5, v.p6, v.p7, v.p12, v.p9, v.p10, v.p11⟩
    else ⟨((v.y + 1) % 4), (v.x), v.p5, v.p6, v.p7, v.p4, v.p9, v.p10, v.p11, v.p8, v.p13, v.p14, v.p15, v.p12, v.p1, v.p2, v.p3⟩
  else
    if m.2 then ⟨(v.y ), ((v.x + 3) % 4), v.p1, v.p2, v.p3, v.p7, v.p4, v.p5, v.p6, v.p11, v.p8, v.p9, v.p10, v.p15, v.p12, v.p13, v.p14⟩
    else ⟨(v.y ), ((v.x + 1) % 4), v.p1, v.p2, v.p3, v.p5, v.p6, v.p7, v.p4, v.p9, v.p10, v.p11, v.p8, v.p13, v.p14, v.p15, v.p12⟩
def hashV (v : V) := ((((((((((((((((v.y * 4 + v.x) * 16 + v.p1) * 16 + v.p2) * 16 + v.p3) * 16 + v.p4) * 16 + v.p5) * 16 + v.p6) * 16 + v.p7) * 16 + v.p8) * 16 + v.p9) * 16 + v.p10) * 16 + v.p11) * 16 + v.p12) * 16 + v.p13) * 16 + v.p14) * 16 + v.p15)

theorem shift_correct (a : B) (m : M) : view (slide a m) = shiftV (view a) m := by
  unfold view
  rw [center_step]
  rcases m with ⟨i,j⟩
  cases i <;> cases j <;> rfl

theorem twice_delta : ∀ z : F, delta (delta z true) true = delta (delta z false) false := by decide
theorem twice_pull (a i : Pt) (v : Bool) :
    pull a (pull (go a (v,true)) i (v,true)) (v,true) =
    pull a (pull (go a (v,false)) i (v,false)) (v,false) := by
  cases v
  · by_cases h : i.1=a.1 <;> simp [pull,active,go,opp,h,twice_delta]
  · by_cases h : i.2=a.2 <;> simp [pull,active,go,opp,h,twice_delta]
theorem twice (a : B) (v : Bool) :
    slide (slide a (v,true)) (v,true) = slide (slide a (v,false)) (v,false) := by
  have g : go (go a.grip (v,true)) (v,true) = go (go a.grip (v,false)) (v,false) := by
    cases v <;> simp [go,twice_delta]
  simp only [slide,g,twice_pull]

-- Alternating nonempty horizontal and vertical runs.
inductive Run : B → B → Bool → Nat → Prop where
  | nil (a : B) (v : Bool) : Run a a v 0
  | one {a b : B} {v : Bool} {n : Nat} (r : Bool) :
    Run (slide a (v,r)) b (!v) n → Run a b v (n+1)
  | two {a b : B} {v : Bool} {n : Nat} :
    Run (slide (slide a (v,false)) (v,false)) b (!v) n → Run a b v (n+2)

variable {a b : B} {n k : Nat} {v : Bool}
theorem Run.walk (h : Run a b v n) : Walk a b n := by
  induction h with
  | nil => exact .nil _
  | one r _ ih => exact .cons _ ih
  | two _ ih => exact .cons _ (.cons _ ih)

theorem cancel_run (a : B) (v r : Bool) : slide (slide a (v,r)) (v,!r) = a :=
  slide_rev _ _
theorem triple_run (a : B) (v r : Bool) :
    slide (slide (slide a (v,r)) (v,false)) (v,false) = slide a (v,!r) := by
  cases r
  · rw [← twice, show slide (slide a (v,false)) (v,true) = a from cancel_run _ _ false]
    rfl
  · rw [show slide (slide a (v,true)) (v,false) = a from cancel_run _ _ true]
    rfl

theorem compress_walk (h : Walk a b n) : ∃ i j, j ≤ n ∧ Run a b i j := by
  induction h with
  | nil a => exact ⟨false,0,by decide,.nil a false⟩
  | @cons a b n dir _ ih =>
    rcases dir with ⟨v,r⟩
    obtain ⟨i,j,le,t⟩ := ih
    by_cases e : i=v
    · subst i
      cases t with
      | nil => exact ⟨v,1,by omega,.one r (.nil _ _)⟩
      | @one _ _ _ k s rest =>
        by_cases eq : s=r
        · subst s
          refine ⟨v,k+2,by omega,.two ?_⟩
          cases r
          · exact rest
          · rw [twice] at rest; exact rest
        · have eq' : s=(!r) := by cases r <;> cases s <;> simp_all
          rw [eq',cancel_run] at rest
          exact ⟨!v,k,by omega,rest⟩
      | @two _ _ _ k rest =>
        rw [triple_run] at rest
        exact ⟨v,k+1,by omega,.one (!r) rest⟩
    · have eq : i=(!v) := by cases i <;> cases v <;> simp_all
      subst i
      exact ⟨v,j+1,by omega,.one r t⟩

abbrev Table := Array (List Nat)
def slot (key : Nat) (t : Table) := key % t.size
def has (t : Table) (key : Nat) :=
  (t.getD (slot key t) []).contains key
def insert (t : Table) (key : Nat) : Table :=
  if h : slot key t < t.size then
    t.set ⟨slot key t,h⟩ (key :: t[slot key t])
  else t
theorem size_insert (t : Table) (key : Nat) : (insert t key).size = t.size := by
  unfold insert
  split <;> simp
theorem has_eq (t : Table) (x : Nat) (h : 0<t.size) :
    has t x = true ↔ x ∈ t[x%t.size]'(Nat.mod_lt _ h) := by
  have d := Nat.mod_lt x h
  simp [has,Array.getD,slot,d]
  generalize t[x % t.size] = l
  induction l with
  | nil => simp [List.contains]
  | cons a l ih =>
    simp [List.contains] at ih ⊢
    simp [List.elem,ih]
    cases h : (x==a) with
    | true => simp [eq_of_beq h]
    | false =>
      have e : x≠a := by intro ha; subst a; simp at h
      simp [e,ih]
theorem has_insert (t : Table) (x k : Nat) (h : 0<t.size)
    (e : x=k ∨ has t x = true) : has (insert t k) x = true := by
  have u : 0<(insert t k).size := by rwa [size_insert]
  rw [has_eq _ _ u]
  have b := Nat.mod_lt k h
  simp only [insert,slot,dif_pos b,Array.size_set,Array.getElem_set]
  split
  · rename_i same
    rcases e with rfl|e
    · exact List.mem_cons_self _ _
    · apply List.mem_cons_of_mem
      simp only [same]
      exact (has_eq _ _ h).mp e
  · rcases e with rfl|e
    · contradiction
    · exact (has_eq _ _ h).mp e


def rotate2 (z : V) (v : Bool) := shiftV (shiftV z (v,false)) (v,false)
def visit {α : Type} (f : V → α → α) : Nat → Bool → V → α → α
  | 0,_,z,t => f z t
  | 1,v,z,t => f (shiftV z (v,true)) (f (shiftV z (v,false)) t)
  | n+2,v,z,t =>
    let seed := if n%2=0 then f z t else t
    let p := visit f (n+1) (!v) (shiftV z (v,false)) seed
    let q := visit f (n+1) (!v) (shiftV z (v,true)) p
    visit f n (!v) (rotate2 z v) q
def both {α : Type} (f : V → α → α) (n : Nat) (z : V) (t : α) :=
  visit f n true z (visit f n false z t)
def put (z : V) (t : Table) := insert t (hashV z)
def misses (t : Table) (z : V) (ok : Bool) := ok && !(has t (hashV z))
def checkMeet (h slots : Nat) : Bool :=
  let t := both put h (view home) (Array.mkArray slots [])
  both (misses t) (h+1) (view hard) true

#eval checkMeet 3 17
#print axioms compress_walk
