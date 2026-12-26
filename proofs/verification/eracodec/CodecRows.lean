-- Generated from typed and raw readers over two archive records.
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

end Ghost.EraCodec
