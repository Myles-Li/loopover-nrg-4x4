-- SPDX-License-Identifier: MIT
import Lower
namespace NRG
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

-- Each record specifies a grip square and the fifteen remaining labels.
def readDigit (raw : ByteArray) (i j : Nat) := (raw.get! (16*i+j)).toNat - 65
def record (raw : ByteArray) (i : Nat) : V :=
  let a := readDigit raw i 0
  ⟨a/4, a%4,readDigit raw i 1,readDigit raw i 2,readDigit raw i 3,readDigit raw i 4,readDigit raw i 5,readDigit raw i 6,readDigit raw i 7,readDigit raw i 8,readDigit raw i 9,readDigit raw i 10,readDigit raw i 11,readDigit raw i 12,readDigit raw i 13,readDigit raw i 14,readDigit raw i 15⟩
def inventory (row : Nat → V) : Nat → Table → Table
  | 0,t => t
  | n+1,t => inventory row n (put (row n) t)

def AnyMove (f : M → Bool) := f R || f D || f L || f U
def exitTest (t : Table) (z : V) :=
  AnyMove fun m => AnyMove fun l => !(has t (hashV (shiftV (shiftV z m) l)))
def checkEvery (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && checkEvery f n
def checkExit (raw : ByteArray) (n : Nat) : Bool :=
  let row := record raw
  let t := inventory row n (Array.mkArray 4194301 [])
  checkEvery (fun i => exitTest t (row i)) n

theorem any_iff (f : M → Bool) : AnyMove f = true → ∃ m, f m = true := by
  simp only [AnyMove,Bool.or_eq_true]
  rintro (((h|h)|h)|h)
  · exact ⟨R,h⟩
  · exact ⟨D,h⟩
  · exact ⟨L,h⟩
  · exact ⟨U,h⟩

theorem every_true {f : Nat → Bool} {n : Nat} (h : checkEvery f n = true)
    (i : Nat) (l : i<n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [checkEvery,Bool.and_eq_true] at h
    by_cases e : i=n
    · exact e.symm ▸ h.1
    · exact ih h.2 (by omega)

theorem inventory_hit (row : Nat → V) (k : Nat) (n : Nat) (t : Table)
    (positive : 0<t.size)
    (seen : has t k = true ∨ ∃ i, i<n ∧ hashV (row i)=k) :
    has (inventory row n t) k = true := by
  induction n generalizing t with
  | zero =>
    rcases seen with h|⟨_,e,_⟩
    · exact h
    · omega
  | succ n ih =>
    rw [inventory]
    have pos : 0<(put (row n) t).size := by unfold put;rw [size_insert];exact positive
    apply ih _ pos
    rcases seen with h|⟨i,e,u⟩
    · exact .inl (has_insert _ _ _ positive (.inr h))
    · by_cases c : i=n
      · subst i; exact .inl (has_insert _ _ _ positive (.inl u.symm))
      · exact .inr ⟨i,by omega,u⟩

-- This states precisely which external computation is still used.
def ContainsHoles (raw : ByteArray) (n : Nat) : Prop :=
  ∀ b, Reach b → colour b.grip=0 → ¬Walk b home 36 →
    ∃ i, i<n ∧ view b=record raw i
theorem upper_of_exit (raw : ByteArray) (n : Nat)
    (all : ContainsHoles raw n) (checked : checkExit raw n = true) : Global 39 := by
  apply (parity_bound 38).mpr
  intro b r even
  by_cases e : Walk b home 36
  · exact pad e (by decide) (by decide)
  obtain ⟨i,hi,hb⟩ := all b r even e
  let row := record raw
  let t := inventory row n (Array.mkArray 4194301 [])
  have ok : exitTest t (row i) = true :=
    every_true (f:=fun j => exitTest t (row j)) checked i hi
  obtain ⟨m,lm⟩ := any_iff _ ok
  obtain ⟨l,ll⟩ := any_iff _ lm
  refine .cons m (.cons l ?_)
  apply Classical.byContradiction
  intro no
  have a : colour (slide b m).grip + colour b.grip=1 :=
    colour_go b.grip.1 b.grip.2 m.1 m.2
  have c : colour (slide (slide b m) l).grip + colour (slide b m).grip=1 :=
    colour_go (slide b m).grip.1 (slide b m).grip.2 l.1 l.2
  obtain ⟨j,hj,ej⟩ := all _ (reach_step (reach_step r m) l) (by omega) no
  rw [shift_correct,shift_correct,hb] at ej
  have h : has t (hashV (shiftV (shiftV (row i) m) l)) = true :=
    inventory_hit row _ _ _ (by simp) (.inr ⟨j,hj,congrArg hashV ej.symm⟩)
  simp [h] at ll
#print axioms upper_of_exit
end NRG
