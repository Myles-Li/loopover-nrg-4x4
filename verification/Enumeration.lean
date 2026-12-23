-- SPDX-License-Identifier: MIT
import Lower
namespace NRG
set_option maxRecDepth 4096
set_option maxHeartbeats 3500000

def Ends (a b : B) (v : Bool) (n : Nat) : Prop :=
  ∃ k, k ≤ n ∧ k%2=n%2 ∧ Run a b v k
theorem ends0 {a b : B} {v : Bool} : Ends a b v 0 → a=b := by
  rintro ⟨k,h,_,t⟩
  exact zero_walk (by simpa [show k=0 by omega] using t.walk)
theorem ends1 {a b : B} {v : Bool} : Ends a b v 1 →
    slide a (v,false)=b ∨ slide a (v,true)=b := by
  rintro ⟨k,h,odd,t⟩
  cases t with
  | nil => omega
  | @one _ _ _ n r run =>
    have e : slide a (v,r)=b := zero_walk (by simpa [show n=0 by omega] using run.walk)
    cases r
    · exact .inl e
    · exact .inr e
  | two => omega
theorem ends2 {a b : B} {v : Bool} {n : Nat} : Ends a b v (n+2) →
    (n%2=0 ∧ a=b) ∨ Ends (slide a (v,false)) b (!v) (n+1) ∨
    Ends (slide a (v,true)) b (!v) (n+1) ∨
    Ends (slide (slide a (v,false)) (v,false)) b (!v) n := by
  rintro ⟨k,h,c,t⟩
  cases t with
  | nil => exact .inl ⟨by omega,rfl⟩
  | @one _ _ _ i r run =>
    cases r
    · exact .inr (.inl ⟨i,by omega,by omega,run⟩)
    · exact .inr (.inr (.inl ⟨i,by omega,by omega,run⟩))
  | @two _ _ _ i run => exact .inr (.inr (.inr ⟨i,by omega,by omega,run⟩))

-- P maintains well-formedness. Q says we have already seen the sought endpoint.
variable {α : Type} (f : V → α → α) (P Q : α → Prop) (b : B)
def Good (P Q : α → Prop) (t u : α) (trigger : Prop) : Prop :=
  P u ∧ (Q t ∨ trigger → Q u)
def Detect : Prop := ∀ a t, P t → Good P Q t (f (view a) t) (a=b)
theorem covered (step : Detect f P Q b) (n : Nat) (a : B) (v : Bool) (t : α) (h : P t) :
    Good P Q t (visit f n v (view a) t) (Ends a b v n) := by
  induction n using Nat.strongInductionOn generalizing a v t with
  | ind n ih =>
    match n with
    | 0 =>
      rw [visit]
      have r := step a t h
      exact ⟨r.1,fun x => r.2 (x.imp_right ends0)⟩
    | 1 =>
      rw [visit,← shift_correct,← shift_correct]
      have r := step (slide a (v,false)) t h
      have s := step (slide a (v,true)) _ r.1
      refine ⟨s.1,?_⟩
      rintro (x|x)
      · exact s.2 (.inl (r.2 (.inl x)))
      rcases ends1 x with e|e
      · exact s.2 (.inl (r.2 (.inr e)))
      · exact s.2 (.inr e)
    | n+2 =>
      let seed := if n%2=0 then f (view a) t else t
      have s : Good P Q t seed (n%2=0 ∧ a=b) := by
        dsimp only [seed]
        split
        · have r := step a t h
          exact ⟨r.1,fun x => r.2 (x.imp_right And.right)⟩
        · exact ⟨h,by rintro (x|x);exact x;exact False.elim (by have := x.1; contradiction)⟩
      have u := ih (n+1) (by omega) (slide a (v,false)) (!v) seed s.1
      have z := ih (n+1) (by omega) (slide a (v,true)) (!v) _ u.1
      have r := ih n (by omega) (slide (slide a (v,false)) (v,false)) (!v) _ z.1
      rw [visit]
      simp only [rotate2,← shift_correct]
      refine ⟨r.1,?_⟩
      rintro (x|x)
      · exact r.2 (.inl (z.2 (.inl (u.2 (.inl (s.2 (.inl x)))))))
      rcases ends2 x with e|e|e|e
      · exact r.2 (.inl (z.2 (.inl (u.2 (.inl (s.2 (.inr e)))))))
      · exact r.2 (.inl (z.2 (.inl (u.2 (.inr e)))))
      · exact r.2 (.inl (z.2 (.inr e)))
      · exact r.2 (.inr e)

theorem hit (step : Detect f P Q b) (n : Nat) (a : B) (t : α) (h : P t)
    (k : Nat) (bound : k≤n) (parity : k%2=n%2) (path : Walk a b k) :
    Q (both f n (view a) t) := by
  obtain ⟨axis,j,le,u⟩ := compress_walk path
  have a1 := u.walk.mod2
  have a2 := path.mod2
  have e : Ends a b axis n := ⟨j,by omega,by omega,u⟩
  have x := covered f P Q b step n a false t h
  have y := covered f P Q b step n a true _ x.1
  cases axis
  · exact y.2 (.inl (x.2 (.inr e)))
  · exact y.2 (.inr e)

def registered (c : B) (t : Table) := has t (hashV (view c)) = true
theorem put_detect (c : B) : Detect put (fun t => 0<t.size) (registered c) c := by
  intro a t h
  constructor
  · change 0<(insert t (hashV (view a))).size
    rw [size_insert]; exact h
  · intro r
    apply has_insert _ _ _ h
    rcases r with q|rfl
    · exact .inr q
    · exact .inl rfl
theorem misses_detect (c : B) (t : Table) (h : registered c t) :
    Detect (misses t) (fun _ => True) (fun x => x=false) c := by
  intro a x _
  refine ⟨trivial,?_⟩
  rintro (rfl|rfl)
  · rfl
  · unfold registered at h
    simp [misses,h]

theorem checked_disjoint (slots : Nat) (positive : slots>0)
    (ok : checkMeet 18 slots = true) :
    ∀ c, EvenBall home c → ¬OddBall hard c := by
  rintro c ⟨i,h,p,left⟩ ⟨j,g,q,right⟩
  let t₀ : Table := Array.mkArray slots []
  have well : 0<t₀.size := by simp [t₀,positive]
  have found := hit put (fun t => 0<t.size) (registered c) c
    (put_detect c) 18 home t₀ well i h p left
  let t₁ := both put 18 (view home) t₀
  have bad : checkMeet 18 slots = false :=
    hit (misses t₁) (fun _ => True) (fun x => x=false) c
      (misses_detect c t₁ found) 19 hard true trivial j g q right
  exact Bool.noConfusion (ok.symm.trans bad)
#print axioms checked_disjoint
end NRG
