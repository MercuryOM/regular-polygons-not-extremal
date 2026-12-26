import Layout
namespace A3.U
def gap (a b : ℕ) := (a-b)+(b-a)
def within (f : Fan) (a b : ℕ) := decide (f.s.l ≤ a ∧ a ≤ f.s.r ∧ f.hub = b)
def linked (fs : List Fan) (a b : ℕ) := fs.any fun f => within f a b
def link (fs : List Fan) (a b : ℕ) :=
  if linked fs a b || linked fs b a then high (gap a b) + 8 else arc (gap a b) + 8
def way (fs : List Fan) (b : ℕ) : List ℕ → ℕ → ℕ
  | [], a => link fs a b
  | p::ps, a => link fs a p + way fs b ps p
def port (f : Fan) (k : ℕ) := if k = 0 then f.s.l else if k = 1 then f.s.r else f.hub
def width (f : Fan) (a b : ℕ) := max (f.hub-a) (b-f.hub)
def fare (f : Fan) (a b k : ℕ) :=
  if k = 0 then arc (b-f.s.l)+8 else if k = 1 then arc (f.s.r-a)+8 else high (width f a b)+8
def good (f : Fan) := decide (f.s.r ≤ M ∧ f.hub ≤ M ∧ width f f.s.l f.s.r ≤ 5000000000)
def rate : ℕ := 1445200
def short : ℕ := 4500000000
inductive Tree where
  | near
  | run (k l : ℕ) (ps : List ℕ)
  | hor (p q : Tree)
  | ver (p q : Tree)
def covers (fs : List Fan) (f g : Fan) : Tree → ℕ → ℕ → ℕ → ℕ → Bool
  | .near,a,b,c,d => decide (d ≤ a + short ∨ b + M ≤ c + short)
  | .run k l ps,a,b,c,d =>
    ps.all (fun p => decide (p ≤ M)) &&
    decide (1000000 * (fare f a b k + way fs (port g l) ps (port f k) + fare g c d l)
      ≤ rate * min (low (c-b)) (low (d-a)))
  | .hor p q,a,b,c,d =>
    covers fs f g p a ((a+b)/2) c d && covers fs f g q ((a+b)/2) b c d
  | .ver p q,a,b,c,d =>
    covers fs f g p a b c ((c+d)/2) && covers fs f g q a b ((c+d)/2) d
end A3.U
