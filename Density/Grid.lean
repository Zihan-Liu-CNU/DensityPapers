module

public import Density.Core

@[expose] public section

/-! Exact integer exclusion of planar configurations. A box is specified by
its centre and has half-width one. Endpoints have half-width zero. -/
namespace Density.Grid
abbrev Cell := ℤ × ℤ
def low (a b r : ℤ) := max 0 (|a-b|-r)
def high (a b r : ℤ) := |a-b|+r
def ok (m n : ℕ) (r : ℤ) (a b : Cell) : Bool :=
  let L : ℤ := 2*n
  decide (low a.1 b.1 r ^ 2 + low a.2 b.2 r ^ 2 ≤ L^2 ∧
    2*L^2 ≤ (m:ℤ)*(high a.1 b.1 r ^ 2 + high a.2 b.2 r ^ 2))

def cells (m n : ℕ) : List Cell :=
  ((List.range n).flatMap fun (i : ℕ) => (List.range (2*n)).map fun (j : ℕ) =>
    ((2*(i:ℤ)+1,2*((j:ℤ)-n)+1) : Cell)).filter fun a =>
      ok m n 1 a (0,0) && ok m n 1 a (2*n,0)

section
variable (edge : Cell → Cell → Bool)

-- Greedily collect one colour class. The class is checked before pruning.
def pick (xs : List Cell) :=
  xs.foldl (fun acc a => if acc.any (edge a) then acc else a :: acc) []

def cheap : ℕ → List Cell → Bool
  | 0, xs => xs.isEmpty
  | k+1, xs =>
    let g := pick edge xs
    g.all (fun a => g.all fun b => !(edge a b)) &&
      cheap k (xs.filter fun a => !(g.contains a))

def reject : ℕ → ℕ → List Cell → Bool
  | _, 0, _ => false
  | _, _+1, [] => true
  | 0, _+1, _::_ => false
  | fuel+1, k+1, a::xs =>
      cheap edge k (a::xs) ||
        (reject fuel k ((a::xs).filter (edge a)) && reject fuel (k+1) xs)
end

def check (m n : ℕ) :=
  let l := cells m n
  reject (ok m n 2) (l.length+1) (m-2) l

def mesh : ℕ → ℕ
  | 5 => 24 | 6 => 16 | 7 => 12 | 8 => 12 | 9 => 14 | 10 => 16 | 11 => 14 | _ => 0


section Soundness
open scoped Classical
variable {α : Type} {edge : Cell → Cell → Bool} {f : α → Cell}

theorem cheap_sound {k : ℕ} {l : List Cell} (hc : cheap edge k l = true)
    (S : Finset α) (mem : ∀ x ∈ S, f x ∈ l)
    (adj : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → edge (f x) (f y) = true) : S.card ≤ k := by
  induction k generalizing S l with
  | zero =>
    have hl : l = [] := by simpa [cheap] using hc
    have he : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by simpa [hl] using mem x hx
    simp [he]
  | succ k ih =>
    let g := pick edge l
    rw [cheap,Bool.and_eq_true] at hc
    have ind : ∀ a ∈ g, ∀ b ∈ g, edge a b = false := by
      simpa only [List.all_eq_true,Bool.not_eq_true'] using hc.1
    by_cases he : ∃ x ∈ S, f x ∈ g
    · obtain ⟨x,hx,hg⟩ := he
      have h := ih hc.2 (S.erase x) (by
        intro y hy
        obtain ⟨hne,hy⟩ := Finset.mem_erase.mp hy
        have hn : f y ∉ g := fun hh => Bool.false_ne_true
          ((ind _ hh _ hg).symm.trans (adj y hy x hx hne))
        exact List.mem_filter.mpr ⟨mem y hy,by simpa [g] using hn⟩)
        (fun _ hy _ hz => adj _ (Finset.mem_erase.mp hy).2 _ (Finset.mem_erase.mp hz).2)
      rw [Finset.card_erase_of_mem hx] at h
      omega
    · have h := ih hc.2 S (fun x hx => List.mem_filter.mpr ⟨mem x hx,by
        have hn : f x ∉ g := fun hh => he ⟨x,hx,hh⟩
        simpa [g] using hn⟩) adj
      omega

theorem reject_sound {fuel k : ℕ} {l : List Cell} (hc : reject edge fuel k l = true)
    (S : Finset α) (mem : ∀ x ∈ S, f x ∈ l)
    (adj : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → edge (f x) (f y) = true) : S.card < k := by
  induction fuel generalizing k l S with
  | zero =>
    cases k <;> cases l <;> simp [reject] at hc
    have he : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by simpa using mem x hx
    simp [he]
  | succ fuel ih =>
    cases k with
    | zero => simp [reject] at hc
    | succ k =>
      cases l with
      | nil =>
        have he : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by simpa using mem x hx
        simp [he]
      | cons a l =>
        rw [reject,Bool.or_eq_true,Bool.and_eq_true] at hc
        rcases hc with h|⟨ha,ht⟩
        · exact Nat.lt_succ_of_le (cheap_sound h S mem adj)
        by_cases he : ∃ x ∈ S, f x = a
        · obtain ⟨x,hx,rfl⟩ := he
          have h := ih ha (S.erase x) (by
            intro y hy
            obtain ⟨hne,hy⟩ := Finset.mem_erase.mp hy
            exact List.mem_filter.mpr ⟨mem y hy,adj x hx y hy hne.symm⟩)
            (fun _ hy _ hz => adj _ (Finset.mem_erase.mp hy).2 _ (Finset.mem_erase.mp hz).2)
          rw [Finset.card_erase_of_mem hx] at h
          omega
        · exact ih ht S (fun x hx => (List.mem_cons.mp (mem x hx)).resolve_left
            (fun e => he ⟨x,hx,e⟩)) adj
end Soundness
namespace Bits

/- A bit represents one grid cell. Each row encodes its possible neighbours.
The certificate either gives independent colour classes or splits on a cell.
The verifier checks coverage, every required non-edge, and both branches. -/
def minus (x y : Nat) := x ^^^ (x &&& y)
def row (rs : List Nat) (i : Nat) := rs[i]?.getD 0

def encode : List Bool → Nat
  | [] => 0
  | b::bs => (if b then 1 else 0) ||| (encode bs <<< 1)

def rows (edge : Cell → Cell → Bool) (l : List Cell) :=
  l.map fun a => encode (l.map (edge a))

def mask : List Nat → Nat
  | [] => 0
  | i::is => 2^i ||| mask is

def independent (rs g : List Nat) :=
  g.all fun i => (row rs i &&& mask g) == 0

def cover (rs : List Nat) : Nat → List (List Nat) → Bool
  | s, [] => s == 0
  | s, g::gs => independent rs g && cover rs (minus s (mask g)) gs

inductive Tree where
  | leaf (groups : List (List Nat))
  | split (pivot : Nat) (inside outside : Tree)

def verify (rs : List Nat) : Tree → Nat → Nat → Bool
  | .leaf gs,k,s => decide (gs.length < k) && cover rs s gs
  | .split _ _ _,0,_ => false
  | .split i a b,k+1,s =>
    verify rs a k (s &&& row rs i) && verify rs b (k+1) (minus s (2^i))

def run (rs : List Nat) (k : Nat) (t : Tree) :=
  verify rs t k (2^rs.length-1)

open scoped Classical

@[simp] theorem bit_minus (x y i : Nat) :
    (minus x y).testBit i = (x.testBit i && !y.testBit i) := by
  rw [minus,Nat.testBit_xor,Nat.testBit_and]
  cases x.testBit i <;> cases y.testBit i <;> rfl

@[simp] theorem bit_mask (g : List Nat) (i : Nat) :
    (mask g).testBit i = true ↔ i ∈ g := by
  induction g with
  | nil => simp [mask]
  | cons a g ih =>
    rw [mask,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,ih,List.mem_cons,eq_comm (a := a)]

theorem nonedge {rs g : List Nat} {i j : Nat} (h : independent rs g = true)
    (a : i ∈ g) (b : j ∈ g) : (row rs i).testBit j = false := by
  have e : row rs i &&& mask g = 0 := eq_of_beq (List.all_eq_true.mp h i a)
  have t := congrArg (fun n : Nat => n.testBit j) e
  simpa [Nat.testBit_and,(bit_mask g j).mpr b] using t

variable {α : Type} {f : α → Nat} {rs : List Nat}

def Clique (rs : List Nat) (f : α → Nat) (S : Finset α) :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (row rs (f x)).testBit (f y) = true

theorem Clique.erase {S : Finset α} (a : Clique rs f S) (x : α) : Clique rs f (S.erase x) :=
  fun y hy z hz => a y (Finset.mem_erase.mp hy).2 z (Finset.mem_erase.mp hz).2

theorem cover_sound {gs : List (List Nat)} {s : Nat} (h : cover rs s gs = true)
    (S : Finset α) (mem : ∀ x ∈ S, s.testBit (f x) = true) (adj : Clique rs f S) :
    S.card ≤ gs.length := by
  induction gs generalizing S s with
  | nil =>
    have e : s = 0 := by simpa [cover] using h
    have z : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by simpa [e] using mem x hx
    simp [z]
  | cons g gs ih =>
    rw [cover,Bool.and_eq_true] at h
    have remain (x : α) (hx : x ∈ S) (n : f x ∉ g) :
        (minus s (mask g)).testBit (f x) = true := by
      have z : (mask g).testBit (f x) = false := Bool.eq_false_iff.mpr fun e => n ((bit_mask _ _).mp e)
      simp [mem x hx,z]
    by_cases ex : ∃ x ∈ S, f x ∈ g
    · obtain ⟨x,hx,gx⟩ := ex
      have a := ih h.2 (S.erase x) (by
        intro y hy
        obtain ⟨ne,hy⟩ := Finset.mem_erase.mp hy
        exact remain y hy (fun gy => Bool.false_ne_true
          ((nonedge h.1 gy gx).symm.trans (adj y hy x hx ne)))) (adj.erase x)
      rw [Finset.card_erase_of_mem hx] at a
      simp only [List.length_cons]
      omega
    · exact Nat.le_succ_of_le (ih h.2 S (fun x hx => remain x hx (fun b => ex ⟨x,hx,b⟩)) adj)

theorem verify_sound {t : Tree} {k s : Nat} (h : verify rs t k s = true) (S : Finset α)
    (mem : ∀ x ∈ S, s.testBit (f x) = true) (adj : Clique rs f S) : S.card < k := by
  induction t generalizing S k s with
  | leaf gs =>
    rw [verify,Bool.and_eq_true,decide_eq_true_eq] at h
    exact (cover_sound h.2 S mem adj).trans_lt h.1
  | split i a b ia ib =>
    cases k with
    | zero => simp [verify] at h
    | succ k =>
      rw [verify,Bool.and_eq_true] at h
      by_cases ex : ∃ x ∈ S, f x = i
      · obtain ⟨x,hx,e⟩ := ex
        have z := ia h.1 (S.erase x) (by
          intro y hy
          obtain ⟨ne,hy⟩ := Finset.mem_erase.mp hy
          rw [Nat.testBit_and,Bool.and_eq_true,← e]
          exact ⟨mem y hy,adj x hx y hy ne.symm⟩) (adj.erase x)
        rw [Finset.card_erase_of_mem hx] at z
        omega
      · exact ib h.2 S (fun x hx => by
          have ne : i ≠ f x := fun e => ex ⟨x,hx,e.symm⟩
          simp [mem x hx,ne]) adj

theorem encode_bit (l : List Bool) (i : Nat) :
    (encode l).testBit i = l[i]?.getD false := by
  induction l generalizing i with
  | nil => simp [encode]
  | cons b l ih =>
    cases i with
    | zero => cases b <;> simp [encode]
    | succ i =>
      have z : (1:Nat).testBit (i+1) = false := by
        simpa using (Nat.testBit_two_pow (n := 0) (m := i+1))
      cases b <;> simp [encode,Nat.testBit_shiftLeft,z,ih]

theorem run_sound {edge : Cell → Cell → Bool} {l : List Cell} {k : Nat}
    {t : Tree} (h : run (rows edge l) k t = true) (S : Finset α) {g : α → Cell}
    (mem : ∀ x ∈ S, g x ∈ l)
    (adj : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → edge (g x) (g y) = true) : S.card < k := by
  apply verify_sound (f := fun x => l.idxOf (g x)) h S
  · intro x hx
    simpa [rows,Nat.testBit_two_pow_sub_one] using List.idxOf_lt_length_iff.mpr (mem x hx)
  · intro x hx y hy ne
    simp [row,rows,List.getElem?_idxOf (mem x hx),encode_bit,List.getElem?_idxOf (mem y hy),adj x hx y hy ne]

end Bits

/-- For each grid the kernel checks a finite exclusion certificate. -/
def Tests : Prop := ∀ m, 5 ≤ m → m ≤ 11 →
  ∃ t, Bits.run (Bits.rows (ok m (mesh m) 2) (cells m (mesh m))) (m-2) t = true
end Density.Grid
