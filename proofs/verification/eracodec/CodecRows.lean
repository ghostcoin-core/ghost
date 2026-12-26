-- Generated from typed and raw readers over local archive fixtures.
import CodecWork

namespace Ghost.EraCodec

structure Sample where
  index : Int
  first : Int
  sizes : List Nat

structure Mark where
  more : Bool
  next : Nat
  current : Nat
  failed : Bool
  present : Bool
  reused : Nat
  calls : List Int
  deriving DecidableEq

structure Trial where
  typed : Bool
  failAt : Nat
  marks : List Mark

def initialNumber : Nat := 100
def firstSample : Sample := ⟨8502,8,[199,3807,129,32]⟩
def secondSample : Sample := ⟨8510,4207,[238,3807,130,32]⟩

def trials : List Trial := [
  ⟨false,0,[⟨true,101,100,false,true,0,[8502,8,215,4030,4167]⟩,
    ⟨false,101,100,true,false,0,[8510]⟩,
    ⟨true,102,101,false,true,0,[8510,4207,4453,8268,8406]⟩,
    ⟨false,102,101,false,false,0,[]⟩]⟩,
  ⟨false,1,[⟨true,101,100,false,true,0,[8502,8,215,4030,4167]⟩,
    ⟨true,101,100,true,false,0,[8510,4207]⟩,
    ⟨true,102,101,false,true,0,[8510,4207,4453,8268,8406]⟩,
    ⟨false,102,101,false,false,0,[]⟩]⟩,
  ⟨false,2,[⟨true,101,100,false,true,0,[8502,8,215,4030,4167]⟩,
    ⟨true,101,100,true,false,0,[8510,4207,4453]⟩,
    ⟨true,102,101,false,true,0,[8510,4207,4453,8268,8406]⟩,
    ⟨false,102,101,false,false,0,[]⟩]⟩,
  ⟨false,3,[⟨true,101,100,false,true,0,[8502,8,215,4030,4167]⟩,
    ⟨true,101,100,true,false,0,[8510,4207,4453,8268]⟩,
    ⟨true,102,101,false,true,0,[8510,4207,4453,8268,8406]⟩,
    ⟨false,102,101,false,false,0,[]⟩]⟩,
  ⟨false,4,[⟨true,101,100,false,true,0,[8502,8,215,4030,4167]⟩,
    ⟨true,101,100,true,false,0,[8510,4207,4453,8268,8406]⟩,
    ⟨true,102,101,false,true,0,[8510,4207,4453,8268,8406]⟩,
    ⟨false,102,101,false,false,0,[]⟩]⟩,
  ⟨false,5,[⟨true,101,100,false,true,0,[8502,8,215,4030,4167]⟩,
    ⟨true,102,101,false,true,0,[8510,4207,4453,8268,8406]⟩,
    ⟨false,102,101,false,false,0,[]⟩]⟩,
  ⟨true,0,[⟨true,101,100,false,true,0,[8502,8,215,4030,4167]⟩,
    ⟨false,101,100,true,false,0,[8510]⟩,
    ⟨true,102,101,false,true,0,[8510,4207,4453,8268,8406]⟩,
    ⟨false,102,101,false,false,0,[]⟩]⟩,
  ⟨true,1,[⟨true,101,100,false,true,0,[8502,8,215,4030,4167]⟩,
    ⟨true,101,100,true,false,0,[8510,4207]⟩,
    ⟨true,102,101,false,true,0,[8510,4207,4453,8268,8406]⟩,
    ⟨false,102,101,false,false,0,[]⟩]⟩,
  ⟨true,2,[⟨true,101,100,false,true,0,[8502,8,215,4030,4167]⟩,
    ⟨true,101,100,true,false,0,[8510,4207,4453]⟩,
    ⟨true,102,101,false,true,0,[8510,4207,4453,8268,8406]⟩,
    ⟨false,102,101,false,false,0,[]⟩]⟩,
  ⟨true,3,[⟨true,101,100,false,true,0,[8502,8,215,4030,4167]⟩,
    ⟨true,101,100,true,false,0,[8510,4207,4453,8268]⟩,
    ⟨true,102,101,false,true,0,[8510,4207,4453,8268,8406]⟩,
    ⟨false,102,101,false,false,0,[]⟩]⟩,
  ⟨true,4,[⟨true,101,100,false,true,0,[8502,8,215,4030,4167]⟩,
    ⟨true,101,100,true,false,0,[8510,4207,4453,8268,8406]⟩,
    ⟨true,102,101,false,true,0,[8510,4207,4453,8268,8406]⟩,
    ⟨false,102,101,false,false,0,[]⟩]⟩,
  ⟨true,5,[⟨true,101,100,false,true,0,[8502,8,215,4030,4167]⟩,
    ⟨true,102,101,false,true,3,[8510,4207,4453,8268,8406]⟩,
    ⟨false,102,101,false,false,0,[]⟩]⟩]

structure Probe where
  block : Option Nat
  raw : Bool
  typed : Bool
  next : Nat
  current : Nat
  slot : Option Int
  deriving DecidableEq

structure Edge where
  bytes : Int
  start : Nat
  count : Nat
  metadataReads : List Int
  steps : List Probe

def edges : List Edge := [
  ⟨265,0,1,[257,241],[⟨some 0,true,true,1,0,some 249⟩,
    ⟨none,false,false,1,0,none⟩,
    ⟨none,false,false,1,0,none⟩]⟩,
  ⟨462,21,2,[454,430],[⟨some 21,true,true,22,21,some 438⟩,
    ⟨some 22,true,true,23,22,some 446⟩,
    ⟨none,false,false,23,22,none⟩,
    ⟨none,false,false,23,22,none⟩]⟩,
  ⟨273,18446744073709551614,1,[265,249],[⟨some 18446744073709551614,true,true,18446744073709551615,18446744073709551614,some 257⟩,
    ⟨none,false,false,18446744073709551615,18446744073709551614,none⟩,
    ⟨none,false,false,18446744073709551615,18446744073709551614,none⟩]⟩,
  ⟨674,18446744073709551613,3,[666,634],[⟨some 18446744073709551613,true,true,18446744073709551614,18446744073709551613,some 642⟩,
    ⟨some 18446744073709551614,true,true,18446744073709551615,18446744073709551614,some 650⟩,
    ⟨some 18446744073709551615,true,true,0,18446744073709551615,some 658⟩,
    ⟨none,false,false,0,18446744073709551615,none⟩,
    ⟨none,false,false,0,18446744073709551615,none⟩]⟩,
  ⟨272,18446744073709551615,1,[264,248],[⟨some 18446744073709551615,true,true,0,18446744073709551615,some 256⟩,
    ⟨none,false,false,0,18446744073709551615,none⟩,
    ⟨none,false,false,0,18446744073709551615,none⟩]⟩]

def owners : List (Bool × Bool × Nat) := [(false,false,0),(false,true,0),(true,false,1),(true,true,0)]

end Ghost.EraCodec
