module
public import OracqVerify.AlgorithmCircuits.Kernels

public section
namespace OracqVerify.AlgorithmCircuits
namespace Arithmetic
open Kernel

def fourier (n k : Nat) : Design :=
  register n (xmask (List.range n) k ++ qft (List.range n))

/-- Haar decomposition in-place. A difference coefficient is tagged by the first set low bit. -/
def haar (n k : Nat) : Design :=
  register n (xmask (List.range n) k ++ (List.range n).flatMap fun i =>
    guard (List.range i) 0 [.h i])

def draper (n k : Nat) : Design :=
  let bits := List.range n
  let dest := spanBits n n
  let phases := bits.flatMap fun i => ((List.range (n-i)).map fun j =>
    Gate.ctrl [i] 1 [.phase (piAngle / (2^(n-1-i-j) : Nat)) (n+j)])
  ⟨[("addend",n),("sum",n)], xmask bits k ++ qft dest ++ phases ++ [.adj (qft dest)], [], some "sum"⟩

def ripple (n k : Nat) : Design := Id.run do
  let mut forward := []
  let mut reversePass := []
  for i in [:n] do
    let a := i
    let b := n+i
    let carry := if i == 0 then 2*n else i-1
    forward := forward ++ [cnot a b, cnot a carry, .ctrl [carry,b] 3 [.x a]]
    reversePass := [.ctrl [carry,b] 3 [.x a], cnot a carry, cnot carry b] ++ reversePass
  return ⟨[("addend",n),("sum",n),("carry",1)], xmask (List.range n) k ++ forward ++ reversePass,
    [], some "sum"⟩

def multiply (n k : Nat) : Design :=
  let dest := spanBits (2*n) (2*n)
  let body := (List.range n).flatMap fun i => (List.range n).map fun j =>
    Gate.ctrl [i,n+j] 3 (increment (dest.drop (i+j)))
  ⟨[("lhs",n),("rhs",n),("product",2*n)], xmask (List.range n) k ++ body, [], some "product"⟩

def polyMultiply (n k : Nat) : Design :=
  let body := (List.range n).flatMap fun i => (List.range n).map fun j =>
    Gate.ctrl [i,n+j] 3 [.x (2*n+i+j)]
  ⟨[("lhs",n),("rhs",n),("coefficients",2*n-1)], xmask (List.range n) k ++ body, [], some "coefficients"⟩

def hamming (n k : Nat) : Design :=
  let width := n.log2+1
  let dest := spanBits n width
  ⟨[("input",n),("weight",width)], xmask (List.range n) k ++
    (List.range n).map (fun i => .ctrl [i] 1 (increment dest)), [], some "weight"⟩

/-- Toggle flag iff A < B, by the unique most significant disagreement. Restore B afterwards. -/
def lessThan (a b : List Nat) (flag : Nat) : Word :=
  let delta := (a.zip b).map fun (x,y) => cnot x y
  delta ++ (a.zipIdx.map fun (x,i) =>
    Gate.ctrl ([x,b[i]!] ++ b.drop (i+1)) 2 [.x flag]) ++ [.adj delta]

def comparator (n k : Nat) : Design :=
  ⟨[("left",n),("right",n),("less",1)], xmask (List.range n) k ++
    lessThan (List.range n) (spanBits n n) (2*n), [], some "less"⟩

/-- Reversible insertion sorting network on three n-bit keys, preserving comparison history. -/
def sorting (n k : Nat) : Design :=
  let keys := (List.range 3).map fun j => spanBits (j*n) n
  let body := [(0,1),(1,2),(0,1)].zipIdx.flatMap fun ((a,b),i) =>
    let f := 3*n+i
    lessThan keys[b]! keys[a]! f ++ [.ctrl [f] 1 ((keys[a]!.zip keys[b]!).flatMap
      fun (u,v) => exchangeBits u v)]
  ⟨[("keys",3*n),("swap_history",3)], xmask (List.range (3*n)) k ++ body, [], some "keys"⟩

def division (n divisor : Nat) : Design :=
  let d := divisor % (2^n-1) + 1
  let remBits := List.range n
  let quotient := spanBits n n
  let steps := (List.range n).reverse.flatMap fun i =>
    let threshold := d * 2^i
    if threshold ≥ 2^n then [] else
      -- [x >= T] = [x=T] xor the disjoint prefixes whose first differing bit exceeds T.
      let ge := guard remBits threshold [.x (n+i)] ++
        ((List.range n).filter fun j => !(threshold.testBit j)).flatMap fun j =>
          guard (remBits.drop j) ((threshold / 2^j)+1) [.x (n+i)]
      let sub := (List.range n).filterMap fun j =>
        if threshold.testBit j then some (Gate.adj (increment (remBits.drop j))) else none
      ge ++ [.ctrl [quotient[i]!] 1 sub]
  ⟨[("remainder",n),("quotient",n)],steps,[],some "quotient"⟩

/-- In-place constant multiplication over Z/(2^n), decomposed into triangular shift-adds. -/
def oddProduct (n k : Nat) : Design :=
  let bits := List.range n
  register n (bits.reverse.flatMap fun i =>
    ((List.range (n-i-1)).filter fun j => k.testBit j).map fun j =>
      Gate.ctrl [i] 1 (increment (bits.drop (i+j+1))))

def linearFeedback (n k : Nat) : Design :=
  let taps := (spanBits 1 (n-1)).filter fun j => k.testBit (j-1)
  let step := taps.map (fun i => cnot i 0) ++ (List.range (n-1)).flatMap (fun i => exchangeBits i (i+1))
  register n [.loop k step]

end Arithmetic
open Arithmetic in
def arithmetic : List Algorithm := [
  ⟨"quantum-fourier-transform","Positive-sign binary Fourier transform of input XOR k.",fourier⟩,
  ⟨"haar-wavelet-transform","Multiresolution Haar coefficients in a low-bit detail layout for input XOR k.",haar⟩,
  ⟨"draper-adder","Fourier-space modular addition with the first operand XOR-offset by k.",draper⟩,
  ⟨"cuccaro-adder","One-carry MAJ/UMA ripple addition with the first operand XOR-offset by k.",ripple⟩,
  ⟨"schoolbook-multiply-accumulate","Accumulate the full binary product; k XOR-offsets the left input.",multiply⟩,
  ⟨"binary-polynomial-multiply","Carryless polynomial convolution over F2; k XOR-offsets the left input.",polyMultiply⟩,
  ⟨"hamming-weight","Count set bits of input XOR k into an initially zero binary counter.",hamming⟩,
  ⟨"unsigned-comparison","Mark unsigned left XOR k < right, preserving both comparator operands.",comparator⟩,
  ⟨"reversible-insertion-sort","Sort three n-bit words with three saved swap flags; k seeds the input bits.",sorting⟩,
  ⟨"restoring-division","Compute quotient and remainder by the fixed divisor 1+k mod (2^n-1).",division⟩,
  ⟨"odd-constant-multiplication","In-place multiplication by 2k+1 modulo 2^n.",oddProduct⟩,
  ⟨"linear-feedback-shift-register","Reversible Fibonacci shift register with k-selected taps iterated k times.",linearFeedback⟩]
end OracqVerify.AlgorithmCircuits
