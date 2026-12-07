def sumList : List Nat → Nat
  | []      => 0
  | x :: xs => x + sumList xs

def sumListAcc (acc : Nat) : List Nat → Nat
  | []      => acc
  | x :: xs => sumListAcc (acc + x) xs

def addOne : List Nat → List Nat
  | []      => []
  | x :: xs => (x + 1) :: addOne xs

def headOr (xs : List Nat) : Nat :=
  let k := match xs with
    | []     => 0
    | x :: _ => x
  k + 100

def addN (n x : Nat) : Nat := n + x

@[noinline] def applyTwice (f : Nat → Nat) (x : Nat) : Nat := f (f x)

def useClosure (y : Nat) : Nat := applyTwice (addN y) 1

def buildArr : Nat → Array Nat → Array Nat
  | 0, a   => a
  | n+1, a => buildArr n (a.push n)

def arrLen (a : Array Nat) : Nat := a.size

def greet (s : String) : String := "hello, " ++ s

def strLen (s : String) : Nat := s.length

def sumTo : Nat → Nat
  | 0   => 0
  | n+1 => (n+1) + sumTo n

def subSat (a b : Nat) : Nat := if a < b then 0 else a - b

def mulTwo (a : Nat) : Nat := a * 2

def helloIO : IO Unit := IO.println "hello"

def countIO (n : Nat) : IO Unit := do
  IO.println s!"n = {n}"
  IO.println "done"

def mainIO : IO Unit := do
  helloIO
  countIO 3
  IO.println s!"sum = {sumList [1, 2, 3]}"

def echoIO : IO Unit := do
  let stdin ← IO.getStdin
  let line ← stdin.getLine
  IO.print s!"got: {line}"

def errIO : IO Unit := do
  let err ← IO.getStderr
  err.putStrLn "oops"

structure Pt where
  x : UInt32
  y : UInt8
  tag : Nat

def mkPt (n : Nat) : Pt := { x := n.toUInt32, y := 7, tag := n }

def ptSum (p : Pt) : Nat := p.x.toNat + p.y.toNat + p.tag

def bumpY (p : Pt) : Pt := { p with y := p.y + 1 }

def wrap8 (a : UInt8) : UInt8 := a + 250

def mixU64 (a b : UInt64) : UInt64 := (a * b) ^^^ (a >>> 3)

def fmath (x y : Float) : Float := (x + y) * 2.0 - Float.sqrt x
def fstr (x : Float) : String := toString x
def fcmp (x y : Float) : Bool := x < y
def fneg (x : Float) : Float := -x
def ffloor (x : Float) : Float := x.floor
def ftoU (x : Float) : UInt64 := x.toUInt64
def fofNat (n : Nat) : Float := n.toFloat
def failIO : IO Unit := throw (IO.userError "boom")

def showF : IO Unit := IO.println (toString (fmath 3.0 4.0))

def mkPair (n : Nat) : Nat × Nat := (n, n + 1)

def pairSum (p : Nat × Nat) : Nat := p.1 + p.2

def pairSwap (p : Nat × Nat) : Nat × Nat := (p.2, p.1)

def maybeSome (n : Nat) : Option Nat := some n

def maybeGet (o : Option Nat) : Nat := o.getD 0

def eitherDefault (b : Bool) : Except String Nat := if b then .ok 7 else .error "bad"

def eitherGet (e : Except String Nat) : Nat := match e with | .ok n => n | .error _ => 0

structure Small where
  x : UInt32
  y : UInt8

def mkSmall (n : Nat) : Small := { x := n.toUInt32, y := 7 }

def smallSum (s : Small) : Nat := s.x.toNat + s.y.toNat

def pairU32 (a b : UInt32) : UInt32 × UInt32 := (a, b)

def pairU32Sum (p : UInt32 × UInt32) : UInt32 := p.1 + p.2

def intCalc (a b : Int) : Int := (a + b) * -2

def intCmp (a b : Int) : Bool := a < b

def intStr (a : Int) : String := toString a

def intNat (a : Int) : Nat := a.toNat

def f32Calc (a b : Float32) : Float32 := (a + b) * Float32.ofNat 2 - a.sqrt

def f32Str (a : Float32) : String := toString a

def baMake (n : Nat) : ByteArray := ByteArray.mk #[n.toUInt8, 2]

def baSum (b : ByteArray) : Nat := (b.get! 0).toNat + (b.get! 1).toNat

def baPushOne (b : ByteArray) : ByteArray := b.push 9

def arrSetOne (a : Array Nat) : Array Nat := a.set! 0 42

def arrGetOne (a : Array Nat) : Nat := a.getD 0 0

def arrAppendOne (a b : Array Nat) : Array Nat := a ++ b

def arrExtractOne (a : Array Nat) : Array Nat := a.extract 1 3

def baSize (b : ByteArray) : Nat := b.size

def interleaveIO : IO Unit := do
  IO.print "a"
  IO.eprint "b"
  IO.print "c"

def envIO (key : String) : IO Unit := do
  match ← IO.getEnv key with
  | some v => IO.print v
  | none => IO.print "none"

def readFileIO (path : String) : IO Unit := do
  let s ← IO.FS.readFile path
  IO.print s

def writeReadIO : IO Unit := do
  IO.FS.writeFile "y.txt" "hello"
  let s ← IO.FS.readFile "y.txt"
  IO.print s

def missingFileIO : IO Unit := do
  let _ ← IO.FS.readFile "missing.txt"
  pure ()

def exitIO : IO Unit := IO.Process.exit 3


def loopTail (n acc : Nat) : Nat :=
  match n with
  | 0 => acc
  | n+1 => loopTail n (acc+1)

def deepTail (n : Nat) : Nat := loopTail n 0

def benchMain : IO Unit := IO.println (toString (deepTail 1000000))

def benchNonTail : IO Unit := IO.println (toString (sumTo 100000))

def handleIO : IO Unit := do
  let h ← IO.FS.Handle.mk "log.txt" .write
  h.putStr "line1\nline2\n"
  h.rewind
  let l ← h.getLine
  IO.print l
  let r ← h.read 3
  let s := match String.fromUTF8? r with
    | some s => s
    | none => ""
  IO.print s
  h.flush

def truncateIO : IO Unit := do
  let h ← IO.FS.Handle.mk "t.txt" .write
  h.putStr "abcdef"
  h.rewind
  let _ ← h.read 3
  h.truncate
  h.rewind
  let s ← h.readToEnd
  IO.print s
