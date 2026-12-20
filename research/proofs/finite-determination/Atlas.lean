import Std
namespace Atlas
inductive Tile | O | A | B | C | D | I | J deriving DecidableEq,Repr
open Tile

def tiles : List Tile := [O,A,B,C,D,I,J]

def has : Tile → Bool → Bool → Bool
  | O,_,_ => false
  | A,x,y => !x && !y
  | B,x,y => !x && y
  | C,x,y => x && !y
  | D,x,y => x && y
  | I,x,y => x == y
  | J,x,y => x != y

def cell (t : Tile) (x y : Bool) : Int := if has t x y then 1 else 0
def sign (t : Tile) := cell t false false + cell t true true -
  cell t false true - cell t true false
def weight (t : Tile) := cell t false false + cell t true true +
  cell t false true + cell t true false

def term (x y : Tile) :=
  cell x false false * cell y true true - cell x false true * cell y true false

def total : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | i+1, f => total i f + f i
def det (u : Nat → Tile) (j : Nat) := total (j+1) fun i => term (u i) (u (j-i))
def times (u v : Nat → Tile) (n : Nat) :=
  total (n+1) fun j => det u j * sign (v (n-j))
def cross (u v : Nat → Tile) (n : Nat) := times u v n - times v u n

def atT (w : List Tile) (i : Nat) := w[i]?.getD O

def one (u v w : Tile) (x y : Bool) : Bool :=
  ((!has u x false || !has v false y || has w false false) &&
   (!has u x false || !has v true y || has w true false) &&
   (!has u x true || !has v false y || has w false true) &&
   (!has u x true || !has v true y || has w true true))

def fits (n : Nat) (w : List Tile) (x y : Bool) :=
  (List.range n).all fun i =>
    (List.range i).all fun j => one (atT w i) (atT w (n-i+j)) (atT w j) x y

def permit (a b c d : Bool) : Tile → Bool
  | O => true
  | A => a
  | B => b
  | C => c
  | D => d
  | I => a && d
  | J => b && c

def allowed (n : Nat) (w : List Tile) : List Tile :=
  tiles.filter (permit (fits n w false false) (fits n w false true)
    (fits n w true false) (fits n w true true))

abbrev State := List Tile × List Tile
def extend (a b : List Tile) (r : Int) (u v : List Tile) : List State :=
  (u.flatMap fun x => (v.filter fun y => r + weight x - weight y == 0).map
    fun y => (a ++ [x],b ++ [y]))
def children (n : Nat) (s : State) :=
  extend s.1 s.2 (cross (atT s.1) (atT s.2) n) (allowed n s.1) (allowed n s.2)
def states : Nat → List State
  | 0 => [([I,J,I],[I,O,O])]
  | n+1 => (states n).flatMap (children (n+3))

end Atlas
