-- SPDX-License-Identifier: MIT
import Init
namespace NRG
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
abbrev F := Fin 4
abbrev Pt := F × F
abbrev M := Bool × Bool  -- vertical, inverse
def delta (i : F) (b : Bool) : F := ⟨(i.val + if b then 3 else 1)%4, by omega⟩
def offset (i j : F) : F := ⟨(i.val+j.val)%4,by omega⟩
def opp (m : M) : M := (m.1,!m.2)
def translate (a i : Pt) : Pt := (offset a.1 i.1,offset a.2 i.2)
def go (a : Pt) (m : M) : Pt :=
  if m.1 then (delta a.1 m.2,a.2) else (a.1,delta a.2 m.2)
def active (a i : Pt) (m : M) : Bool := if m.1 then i.2==a.2 else i.1==a.1
def pull (a i : Pt) (m : M) : Pt := if active a i m then go i (opp m) else i
def relPull (i : Pt) (m : M) : Pt := if active (0,0) i m then i else go i m
structure B where
  grip : Pt
  cells : Pt → Nat
def slide (b : B) (m : M) : B := ⟨go b.grip m,fun i => b.cells (pull b.grip i m)⟩
def center (b : B) : B := ⟨b.grip,fun i => b.cells (translate b.grip i)⟩
def turn (b : B) (m : M) : B := ⟨go b.grip m,fun i => b.cells (relPull i m)⟩
def colour (a : Pt) := (a.1.val + a.2.val)%2
theorem delta_rev : ∀ i : F, ∀ b : Bool, delta (delta i b) (!b) = i := by decide
theorem mark_rev (a : Pt) (m : M) : go (go a m) (opp m) = a := by
  rcases m with ⟨v,b⟩
  cases v <;> simp [go,opp,delta_rev]
theorem pull_rev (a i : Pt) (m : M) :
    pull a (pull (go a m) i (opp m)) m = i := by
  rcases m with ⟨v,b⟩
  rcases i with ⟨x,y⟩
  cases v
  · by_cases h : x = a.1 <;> simp [pull,active,h,go,opp,delta_rev]
  · by_cases h : y = a.2 <;> simp [pull,active,h,go,opp,delta_rev]
theorem slide_rev (a : B) (m : M) : slide (slide a m) (opp m) = a := by
  simp [slide, mark_rev, pull_rev]
theorem colour_go : ∀ x y : F, ∀ v r : Bool,
    colour (go (x,y) (v,r)) + colour (x,y) = 1 := by decide

theorem offset_self : ∀ a x : F, (offset a x == a) = (x==0) := by decide
theorem offset_delta : ∀ a x : F, ∀ r : Bool,
    offset (delta a r) x = offset a (delta x r) := by decide
theorem offset_cancel : ∀ a x : F, ∀ r : Bool,
    delta (offset a (delta x r)) (!r) = offset a x := by decide
theorem pull_center (a i : Pt) (m : M) :
    pull a (translate (go a m) i) m = translate a (relPull i m) := by
  rcases m with ⟨v,b⟩
  cases v <;> simp [pull,go,translate,active,relPull,opp,offset_self,offset_delta] <;>
    split <;> simp [translate,go,offset_cancel]
theorem center_step (a : B) (m : M) : center (slide a m) = turn (center a) m := by
  simp [center,slide,turn,pull_center]

inductive Walk : B → B → Nat → Prop where
  | nil (a : B) : Walk a a 0
  | cons {a b : B} {n : Nat} (m : M) : Walk (slide a m) b n → Walk a b (n+1)

variable {a b c : B} {n k : Nat}
theorem Walk.add (u : Walk a b n) (v : Walk b c k) : Walk a c (n+k) := by
  induction u with
  | nil => simpa using v
  | cons m _ ih =>
    rw [Nat.succ_add]
    exact .cons m (ih v)
theorem Walk.rev (u : Walk a b n) : Walk b a n := by
  induction u with
  | nil => exact .nil _
  | @cons a b n m _ ih =>
    have e : Walk (slide a m) a 1 := .cons (opp m) (by rw [slide_rev];exact .nil _)
    exact ih.add e
theorem Walk.cut (u : Walk a b n) (h : k ≤ n) :
    ∃ c, Walk a c k ∧ Walk c b (n-k) := by
  induction u generalizing k with
  | nil =>
    have : k=0 := by omega
    subst k
    exact ⟨_,.nil _, .nil _⟩
  | @cons a b n m v ih =>
    cases k with
    | zero => exact ⟨a,.nil _,.cons m v⟩
    | succ k =>
      obtain ⟨c,l,r⟩ := ih (k:=k) (by omega)
      exact ⟨c,.cons m l,by simpa using r⟩
theorem Walk.mod2 (u : Walk a b n) :
    (n + colour a.grip)%2 = colour b.grip := by
  induction u with
  | nil a => unfold colour;omega
  | @cons a b n m _ ih =>
    have e : colour (slide a m).grip + colour a.grip = 1 :=
      colour_go a.grip.1 a.grip.2 m.1 m.2
    omega
def EvenBall (a c : B) := ∃ k, k ≤ 18 ∧ k%2=0 ∧ Walk a c k
def Within (a b : B) (r : Nat) := ∃ k, k≤r ∧ Walk a b k
theorem meet36 (hcol : colour a.grip = colour b.grip) :
    Within a b 36 ↔ ∃ c, EvenBall a c ∧ EvenBall b c := by
  constructor
  · rintro ⟨k,bound,p⟩
    have eq := p.mod2
    have even : k%2=0 := by omega
    by_cases small : k≤18
    · exact ⟨b,⟨k,small,even,p⟩,⟨0,by decide,rfl,.nil _⟩⟩
    obtain ⟨c,l,r⟩ := p.cut (k:=18) (by omega)
    exact ⟨c,⟨18,by decide,rfl,l⟩,⟨k-18,by omega,by omega,r.rev⟩⟩
  · rintro ⟨c,⟨i,hi,_,l⟩,⟨j,hj,_,r⟩⟩
    exact ⟨i+j,by omega,l.add r.rev⟩
theorem optimal38 (path : Walk a b 38) (disjoint : ∀ c, EvenBall a c → ¬EvenBall b c) :
    Walk b a 38 ∧ ∀ n, Walk b a n → 38 ≤ n := by
  have eq := path.mod2
  have ca : colour a.grip < 2 := Nat.mod_lt _ (by decide : 0<2)
  have same : colour a.grip = colour b.grip := by omega
  refine ⟨path.rev, ?_⟩
  intro n p
  have e := p.mod2
  by_cases h : n≤36
  · obtain ⟨c,l,r⟩ := (meet36 same).mp ⟨n,h,p.rev⟩
    exact False.elim (disjoint c l r)
  · omega
#print axioms center_step
#print axioms optimal38

def OddBall (a c : B) := ∃ k, k ≤ 19 ∧ k%2=1 ∧ Walk a c k
theorem meet37 (hcol : colour a.grip ≠ colour b.grip) :
    Within a b 37 ↔ ∃ c, EvenBall a c ∧ OddBall b c := by
  constructor
  · rintro ⟨k,bound,p⟩
    have eq := p.mod2
    have ca : colour a.grip < 2 := Nat.mod_lt _ (by decide : 0<2)
    have odd : k%2=1 := by omega
    by_cases small : k≤19
    · exact ⟨a,⟨0,by decide,rfl,.nil _⟩,⟨k,small,odd,p.rev⟩⟩
    obtain ⟨c,l,r⟩ := p.cut (k:=18) (by omega)
    exact ⟨c,⟨18,by decide,rfl,l⟩,⟨k-18,by omega,by omega,r.rev⟩⟩
  · rintro ⟨c,⟨i,hi,_,l⟩,⟨j,hj,_,r⟩⟩
    exact ⟨i+j,by omega,l.add r.rev⟩
theorem optimal39 (path : Walk a b 39) (disjoint : ∀ c, EvenBall a c → ¬OddBall b c) :
    Walk b a 39 ∧ ∀ n, Walk b a n → 39 ≤ n := by
  have eq := path.mod2
  have different : colour a.grip ≠ colour b.grip := by omega
  refine ⟨path.rev, ?_⟩
  intro n p
  have e := p.mod2
  by_cases h : n≤37
  · obtain ⟨c,l,r⟩ := (meet37 different).mp ⟨n,h,p.rev⟩
    exact False.elim (disjoint c l r)
  · omega
def run (b : B) : List M → B
  | [] => b
  | m::ms => run (slide b m) ms
theorem run_walk (b : B) (s : List M) : Walk b (run b s) s.length := by
  induction s generalizing b with
  | nil => exact .nil _
  | cons m ms ih => exact .cons m (ih (slide b m))
def R : M := (false,false)
def D : M := (true,false)
def L : M := (false,true)
def U : M := (true,true)
def home : B := ⟨(0,0),fun i => 4*i.1.val+i.2.val⟩
def word39 : List M := [D,L,D,R,U,R,D,D,R,R,U,L,D,R,D,R,R,U,R,U,L,U,R,D,R,D,L,D,R,U,U,L,L,D,L,L,U,L,L]
def hard : B := run home word39
theorem hard39 (disjoint : ∀ c, EvenBall home c → ¬OddBall hard c) :
    Walk hard home 39 ∧ ∀ n, Walk hard home n → 39 ≤ n :=
  optimal39 (run_walk home word39) disjoint
theorem witness : hard.grip = (2,1) ∧
    (∀ i j : F, hard.cells (i,j) =
      ([11,10,9,8,7,12,5,14,1,0,2,3,15,4,13,6] : List Nat).get! (4*i.val+j.val)) := by
  decide
#print axioms hard39
#print axioms witness

-- A legal board is reachable from the fixed target. No transitivity assumption is used.
def Reach (b : B) := ∃ k, Walk home b k
def Global (n : Nat) := ∀ b, Reach b → Within b home n
def Exact (n : Nat) := Global n ∧ ∃ b, Reach b ∧ ∀ k, Walk b home k → n ≤ k

theorem reach_step (u : Reach a) (m : M) : Reach (slide a m) := by
  obtain ⟨k,p⟩ := u
  exact ⟨k+1,p.add (.cons m (.nil _))⟩
theorem pad (p : Walk a b n) (h : n≤k) (cong : k%2=n%2) : Walk a b k := by
  induction k using Nat.strongInductionOn
  case ind k ih =>
    by_cases e : k=n
    · subst k;exact p
    have q := ih (k-2) (by omega) (by omega) (by omega)
    have eq : k=k-2+1+1 := by omega
    rw [eq]
    exact .cons R (.cons (opp R) (by rw [slide_rev];exact q))
theorem parity_bound (n : Nat) :
    Global (n+1) ↔ ∀ b, Reach b → colour b.grip=n%2 → Walk b home n := by
  constructor
  · intro h b reach same
    obtain ⟨j,le,p⟩ := h b reach
    have e := p.mod2
    have ch : colour home.grip=0 := rfl
    exact pad p (by omega) (by omega)
  · intro h b reach
    by_cases same : colour b.grip=n%2
    · exact ⟨n,by omega,h b reach same⟩
    have u : colour (slide b R).grip + colour b.grip = 1 :=
      colour_go b.grip.1 b.grip.2 false false
    exact ⟨n+1,Nat.le_refl _,.cons R (h _ (reach_step reach R) (by omega))⟩

-- Abstract check of a partitioned computation, including nontrivial stabilizers.
-- The interface uses every representative at which a bit is stored. Injectivity
-- of the chosen normalisation is not needed for this implication.
structure Chart (Key : Type) where
  index : B → Key
  repr : Key → B
  next : Key → M → Key
  valid : ∀ b, Reach b → Reach (repr (index b))
  isometry : ∀ b, Reach b → ∀ n, Walk (repr (index b)) home n ↔ Walk b home n
  adjacent : ∀ k m, next k m = index (slide (repr k) m)
def Marked {Key : Type} (C : Chart Key) (k : Key) : Nat → Prop
  | 0 => C.repr k = home
  | n+1 => ∃ m, Marked C (C.next k m) n
theorem zero_walk (h : Walk a b 0) : a=b := by cases h; rfl
theorem first_walk (h : Walk a b (n+1)) : ∃ m, Walk (slide a m) b n := by
  cases h with
  | cons m t => exact ⟨m,t⟩
theorem marked_exact {Key : Type} (C : Chart Key) (x : Key) (u : Reach (C.repr x)) (n : Nat) :
    Marked C x n ↔ Walk (C.repr x) home n := by
  induction n generalizing x with
  | zero =>
    simp only [Marked]
    constructor
    · intro h;rw [h];exact .nil _
    · exact zero_walk
  | succ n ih =>
    rw [Marked]
    constructor
    · rintro ⟨m,h⟩
      rw [C.adjacent] at h
      have a := reach_step u m
      exact .cons m ((C.isometry _ a n).mp ((ih _ (C.valid _ a)).mp h))
    · intro h
      obtain ⟨m,t⟩ := first_walk h
      refine ⟨m,?_⟩
      rw [C.adjacent]
      have a := reach_step u m
      exact (ih _ (C.valid _ a)).mpr ((C.isometry _ a n).mpr t)
theorem all_marked {Key : Type} (C : Chart Key) (n : Nat) :
    Global (n+1) ↔ ∀ b, Reach b → colour b.grip=n%2 → Marked C (C.index b) n := by
  rw [parity_bound]
  have rule : ∀ b, Reach b → (Marked C (C.index b) n ↔ Walk b home n) :=
    fun b h => (marked_exact C _ (C.valid b h) n).trans (C.isometry b h n)
  exact ⟨fun h b r p => (rule b r).mpr (h b r p),fun h b r p => (rule b r).mp (h b r p)⟩
theorem tail_rule {Key : Type} (C : Chart Key) (x : Key) (n : Nat) :
    ¬Marked C x (n+1) ↔ ∀ m, ¬Marked C (C.next x m) n := by
  simp [Marked]
theorem exact39 {Key : Type} (C : Chart Key)
    (full : ∀ b, Reach b → colour b.grip=0 → Marked C (C.index b) 38)
    (disjoint : ∀ c, EvenBall home c → ¬OddBall hard c) : Exact 39 := by
  exact ⟨(all_marked C 38).mpr full,hard,⟨39,run_walk home word39⟩,(hard39 disjoint).2⟩
#print axioms parity_bound
#print axioms tail_rule
#print axioms exact39

-- Swapping coordinates and negating the horizontal coordinate generate D4.
-- Apply an involution to both the square and the label.
def idx (p : Pt) : Nat := 4*p.1.val+p.2.val
def label (n : Nat) : Pt :=
  (⟨n/4%4,by omega⟩,⟨n%4,by omega⟩)
def flipX (a : Pt) : Pt := (a.1, ⟨(4-a.2.val)%4,by omega⟩)
def swapXY (a : Pt) : Pt := (a.2,a.1)
def flipDir (m : M) : M := (m.1, if m.1 then m.2 else !m.2)
def swapDir (m : M) : M := (!m.1,m.2)
def rename (f : Pt → Pt) (n : Nat) := if n<16 then idx (f (label n)) else n
def reflected (f : Pt → Pt) (b : B) : B :=
  ⟨f b.grip,fun i => rename f (b.cells (f i))⟩
theorem label_id : ∀ i j : F, label (idx (i,j))=(i,j) := by decide
theorem small_idx : ∀ i j : F, idx (i,j)<16 := by decide
theorem name_idx (f : Pt → Pt) (p : Pt) : rename f (idx p)=idx (f p) := by
  have u : label (idx p)=p := label_id p.1 p.2
  simp [rename,small_idx p.1 p.2,u]
structure Mirror (f : Pt → Pt) (d : M → M) : Prop where
  inv : ∀ i, f (f i)=i
  origin : f (0,0)=(0,0)
  walk : ∀ a m, f (go a m)=go (f a) (d m)
  lookup : ∀ a i m, pull a (f i) m=f (pull (f a) i (d m))

theorem swap_mirror : Mirror swapXY swapDir := by
  constructor
  · intro a;rfl
  · rfl
  · rintro a ⟨v,r⟩;cases v <;> rfl
  · rintro a i ⟨v,r⟩;cases v <;> simp [swapXY,swapDir,pull,active,go,opp] <;> split <;> rfl
def neg (x : F) : F := ⟨(4-x.val)%4,by omega⟩
theorem neg_neg : ∀ x : F, neg (neg x)=x := by decide
theorem neg_delta : ∀ x : F, ∀ r : Bool, neg (delta x r)=delta (neg x) (!r) := by decide
theorem neg_eq : ∀ x y : F, (neg x == y)=(x==neg y) := by decide
theorem flip_pair (a : Pt) : flipX a = (a.1,neg a.2) := rfl
theorem flip_mirror : Mirror flipX flipDir := by
  constructor
  · intro a; simp [flip_pair,neg_neg]
  · rfl
  · rintro a ⟨v,r⟩;cases v <;> simp [flip_pair,flipDir,go,neg_delta]
  · rintro a i ⟨v,r⟩;cases v <;> simp [flip_pair,flipDir,pull,active,go,opp,neg_eq]
    all_goals split <;> simp [neg_delta]

variable {f : Pt → Pt} {d : M → M}
theorem Mirror.home_eq (q : Mirror f d) : reflected f home=home := by
  have h : ∀ p, rename f (home.cells (f p))=home.cells p := by
    intro p;change rename f (idx (f p))=idx p
    rw [name_idx,q.inv]
  unfold reflected
  rw [show f home.grip=home.grip from q.origin]
  simp only [h]
theorem Mirror.comm (q : Mirror f d) (b : B) (m : M) :
    reflected f (slide b m)=slide (reflected f b) (d m) := by
  simp only [reflected,slide,q.walk,q.lookup]
theorem Mirror.invol (q : Mirror f d) (b : B) : reflected f (reflected f b)=b := by
  have r : ∀ n, rename f (rename f n)=n := by
    intro n
    by_cases h : n<16
    · have t : idx (label n)=n := by unfold idx label;dsimp;omega
      rw [show rename f n=idx (f (label n)) from if_pos h,name_idx,q.inv,t]
    · simp [rename,h]
  simp only [reflected,q.inv,r]
theorem Mirror.image (q : Mirror f d) (u : Walk a b n) :
    Walk (reflected f a) (reflected f b) n := by
  induction u with
  | nil => exact .nil _
  | cons m _ ih => rw [q.comm] at ih; exact .cons _ ih
theorem Mirror.fixed (q : Mirror f d) (a : B) (n : Nat) :
    Walk (reflected f a) home n ↔ Walk a home n := by
  constructor
  · intro h;have r := q.image h;rw [q.invol,q.home_eq] at r;exact r
  · intro h;have r := q.image h;rw [q.home_eq] at r;exact r
#print axioms swap_mirror
#print axioms flip_mirror
#print axioms Mirror.fixed

-- Every choice of a product of the two concrete mirrors is safe. The choice
-- can depend on the board and may fix only its two-colour mask.
def act : List Bool → B → B
  | [],b => b
  | x::xs,b => act xs (if x then reflected flipX b else reflected swapXY b)
theorem act_fixed (l : List Bool) (a : B) (n : Nat) : Walk (act l a) home n ↔ Walk a home n := by
  induction l generalizing a with
  | nil => exact Iff.rfl
  | cons x l ih =>
    cases x
    · exact (ih _).trans (swap_mirror.fixed a n)
    · exact (ih _).trans (flip_mirror.fixed a n)
def normal (choose : B → List Bool) (b : B) := act (choose b) b
def squareChart (choose : B → List Bool) : Chart B where
  index := normal choose
  repr := id
  next := fun b m => normal choose (slide b m)
  valid := by
    rintro b ⟨k,h⟩
    exact ⟨k,((act_fixed (choose b) b k).mpr h.rev).rev⟩
  isometry := fun b _ n => act_fixed (choose b) b n
  adjacent := fun _ _ => rfl

theorem concrete39 (choose : B → List Bool)
    (full : ∀ b, Reach b → colour b.grip=0 →
      Marked (squareChart choose) (normal choose b) 38)
    (disjoint : ∀ c, EvenBall home c → ¬OddBall hard c) : Exact 39 :=
  exact39 (squareChart choose) full disjoint

-- A separate route from a hole in the penultimate parity ball to optimality.
theorem exact_of_hole (choose : B → List Bool) (n : Nat)
    (full : ∀ b, Reach b → colour b.grip=(n+1)%2 →
       Marked (squareChart choose) (normal choose b) (n+1))
    (h : B) (hr : Reach h) (hc : colour h.grip=n%2)
    (hole : ¬Marked (squareChart choose) (normal choose h) n) : Exact (n+2) := by
  refine ⟨(all_marked (squareChart choose) (n+1)).mpr full,h,hr,?_⟩
  intro k p
  have eq := p.mod2
  have orig : colour home.grip=0 := rfl
  by_cases small : k≤n
  · have q := pad p (k:=n) small (by omega)
    have r := (squareChart choose).valid h hr
    exact False.elim (hole ((marked_exact (squareChart choose) _ r n).mpr
      (((squareChart choose).isometry _ hr n).mpr q)))
  · omega
#print axioms concrete39
#print axioms exact_of_hole


-- The unpruned absolute-board search uses two ordinary balls of radius 19.
theorem balls19 : Within a b 38 ↔ ∃ c, Within a c 19 ∧ Within b c 19 := by
  constructor
  · rintro ⟨j,h,p⟩
    by_cases e : j≤19
    · exact ⟨b,⟨j,e,p⟩,⟨0,by decide,.nil _⟩⟩
    obtain ⟨c,l,r⟩ := p.cut (k:=19) (by omega)
    exact ⟨c,⟨19,by decide,l⟩,⟨j-19,by omega,r.rev⟩⟩
  · rintro ⟨c,⟨i,hi,l⟩,⟨j,hj,r⟩⟩
    exact ⟨i+j,by omega,l.add r.rev⟩
theorem direct39 (none : ∀ c, Within home c 19 → ¬Within hard c 19) :
    Walk hard home 39 ∧ ∀ n, Walk hard home n → 39 ≤ n := by
  refine ⟨(run_walk home word39).rev,?_⟩
  intro k h
  by_cases low : k≤38
  · obtain ⟨c,l,r⟩ := balls19.mp ⟨k,low,h.rev⟩
    exact False.elim (none c l r)
  · omega
#print axioms direct39


-- Board legality, including tracking the same distinguished tile.
def Legal (b : B) :=
  b.cells b.grip = 0 ∧ (∀ i, b.cells i < 16) ∧
    ∀ i j, b.cells i=b.cells j → i=j
theorem legal_home : Legal home := by
  refine ⟨rfl,fun i => small_idx i.1 i.2,?_⟩
  intro i j e
  change idx i=idx j at e
  have l : label (idx i)=i := label_id i.1 i.2
  rw [e] at l
  exact l.symm.trans (label_id j.1 j.2)
theorem opp_opp (m : M) : opp (opp m)=m := by simp [opp]
theorem pull_cancel (a i : Pt) (m : M) : pull (go a m) (pull a i m) (opp m)=i := by
  have e := pull_rev (go a m) i (opp m)
  rwa [mark_rev,opp_opp] at e
theorem carry (a : Pt) (m : M) : pull a (go a m) m=a := by
  have e : active a (go a m) m = true := by
    rcases m with ⟨v,b⟩; cases v <;> simp [active,go]
  simp [pull,e,mark_rev]
theorem legal_slide (h : Legal a) (m : M) : Legal (slide a m) := by
  refine ⟨?_,fun i => h.2.1 _,?_⟩
  · change a.cells (pull a.grip (go a.grip m) m)=0
    rw [carry,h.1]
  · intro i j e
    have x := congrArg (fun z => pull (go a.grip m) z (opp m))
      (h.2.2 (pull a.grip i m) (pull a.grip j m) e)
    simpa only [pull_cancel] using x
theorem legal_walk (p : Walk a b n) (h : Legal a) : Legal b := by
  induction p with
  | nil => assumption
  | cons m _ ih => exact ih (legal_slide h m)
theorem reachable_legal (h : Reach a) : Legal a := by
  obtain ⟨k,p⟩ := h
  exact legal_walk p legal_home

theorem off_neg : ∀ x y : F, offset x (offset (neg x) y)=y := by decide
def uncenter (b : B) : B :=
  ⟨b.grip,fun i => b.cells (translate (neg b.grip.1,neg b.grip.2) i)⟩
theorem center_lossless (a : B) : uncenter (center a)=a := by
  simp [uncenter,center,translate,off_neg]

-- The other labels in each class can be forgotten when finding the next mask.
def red (z : Nat) : Bool :=
  z==1 || z==2 || z==3 || z==4 || z==8 || z==10 || z==12
def Mask (b : B) := (b.grip, fun i => red ((center b).cells i))
def nextMask (k : Pt × (Pt → Bool)) (m : M) := (go k.1 m,fun i => k.2 (relPull i m))
theorem mask_edge (b : B) (m : M) : Mask (slide b m)=nextMask (Mask b) m := by
  unfold Mask
  rw [center_step]
  rfl
theorem one_neighbour (x : Mask a=Mask b) (m : M) :
    Mask (slide a m)=Mask (slide b m) := by rw [mask_edge,mask_edge,x]
theorem red_flip : ∀ z : Fin 16, red (rename flipX z.val)=red z.val := by decide
theorem red_swap : ∀ z : Fin 16, red (rename swapXY z.val)=red z.val := by decide
#print axioms reachable_legal
#print axioms center_lossless
#print axioms one_neighbour
#print axioms red_flip
#print axioms red_swap


theorem neg_off : ∀ a b : F, neg (offset a b)=offset (neg a) (neg b) := by decide
theorem mask_reflect (g : Pt → Pt) (inv : ∀ p, g (g p)=p)
    (add : ∀ i j, g (translate i j)=translate (g i) (g j))
    (ok : ∀ z : Fin 16, red (rename g z.val)=red z.val)
    (valid : Legal a) :
    Mask (reflected g a)=(g (Mask a).1, fun i => (Mask a).2 (g i)) := by
  apply Prod.ext
  · rfl
  · funext i
    change red (rename g (a.cells (g (translate (g a.grip) i)))) =
      red (a.cells (translate a.grip (g i)))
    rw [add]
    have back : g (g a.grip) = a.grip := by
      exact inv a.grip
    rw [back]
    exact ok ⟨_,valid.2.1 _⟩
theorem mask_act (l : List Bool) (u : Reach a) (v : Reach b) (eq : Mask a=Mask b) :
    Mask (act l a)=Mask (act l b) := by
  induction l generalizing a b with
  | nil => exact eq
  | cons x l ih =>
    cases x
    · apply ih ((squareChart (fun _ => [false])).valid a u)
        ((squareChart (fun _ => [false])).valid b v)
      have m (c : B) (h : Reach c) :=
        mask_reflect swapXY swap_mirror.inv (by intros;rfl) red_swap (reachable_legal h)
      change Mask (reflected swapXY a)=Mask (reflected swapXY b)
      rw [m a u,m b v,eq]
    · apply ih ((squareChart (fun _ => [true])).valid a u)
        ((squareChart (fun _ => [true])).valid b v)
      have m (c : B) (h : Reach c) :=
        mask_reflect flipX flip_mirror.inv
          (by intros;simp [flip_pair,translate,neg_off]) red_flip (reachable_legal h)
      change Mask (reflected flipX a)=Mask (reflected flipX b)
      rw [m a u,m b v,eq]
#print axioms mask_act


-- No reachability hypothesis is needed to interpret a bit for a concrete chart.
theorem mark_physical (choose : B → List Bool) (b : B) (n : Nat) :
    Marked (squareChart choose) b n ↔ Walk b home n := by
  induction n generalizing b with
  | zero =>
    change b=home ↔ Walk b home 0
    exact ⟨fun e => by rw [e];exact .nil _, zero_walk⟩
  | succ n ih =>
    rw [Marked]
    constructor
    · rintro ⟨m,h⟩
      exact .cons m ((act_fixed (choose (slide b m)) _ n).mp ((ih _).mp h))
    · intro p
      obtain ⟨m,t⟩ := first_walk p
      exact ⟨m,(ih _).mpr ((act_fixed (choose (slide b m)) _ n).mpr t)⟩
theorem bit_physical (choose : B → List Bool) (b : B) (n : Nat) :
    Marked (squareChart choose) (normal choose b) n ↔ Walk b home n :=
  (mark_physical choose _ n).trans (act_fixed (choose b) b n)

-- X can be any move-closed superset containing the goal. If all its bits
-- on one colour are set, its equality with the reachable set follows.
theorem exhaustion (X : B → Prop) (origin : X home)
    (edge : ∀ a, X a → ∀ m, X (slide a m))
    (choose : B → List Bool) (d : Nat)
    (full : ∀ a, X a → colour a.grip=d%2 →
      Marked (squareChart choose) (normal choose a) d) :
    (∀ a, X a ↔ Reach a) ∧ Global (d+1) := by
  have closed : ∀ a b n, Walk a b n → X a → X b := by
    intro a b n p
    induction p with
    | nil => exact fun h => h
    | cons m _ ih => exact fun h => ih (edge _ h m)
  have inside : ∀ a, Reach a → X a := by
    rintro a ⟨k,p⟩; exact closed _ _ _ p origin
  have solve : ∀ a, X a → Within a home (d+1) := by
    intro a h
    by_cases c : colour a.grip=d%2
    · exact ⟨d,by omega,(bit_physical choose a d).mp (full a h c)⟩
    · have t : colour (slide a R).grip + colour a.grip = 1 :=
        colour_go a.grip.1 a.grip.2 false false
      exact ⟨d+1,Nat.le_refl _,.cons R ((bit_physical choose _ _).mp
        (full _ (edge _ h R) (by omega)))⟩
  refine ⟨fun a => ⟨?_,inside a⟩,fun a h => solve a (inside _ h)⟩
  intro h
  obtain ⟨k,_,p⟩ := solve a h
  exact ⟨k,p.rev⟩

theorem certified39 (X : B → Prop) (origin : X home)
    (edge : ∀ a, X a → ∀ m, X (slide a m))
    (choose : B → List Bool)
    (full : ∀ a, X a → colour a.grip=0 →
       Marked (squareChart choose) (normal choose a) 38)
    (none : ∀ c, Within home c 19 → ¬Within hard c 19) :
    (∀ a, X a ↔ Reach a) ∧ Exact 39 := by
  have h := exhaustion X origin edge choose 38 full
  exact ⟨h.1,h.2,hard,⟨39,run_walk home word39⟩,(direct39 none).2⟩
#print axioms mark_physical
#print axioms exhaustion
#print axioms certified39
