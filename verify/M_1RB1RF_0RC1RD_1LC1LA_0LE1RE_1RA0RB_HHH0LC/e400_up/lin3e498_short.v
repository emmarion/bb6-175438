From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3s7_blk lin3r20_jumpc lin3e19_can.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e12_inv2 lin3e495_res lin3e9_inv lin3e12_unit2.
Local Open Scope N_scope.
Definition land_number (P:N) (h:nat) (c : Z) : bool :=
  let Ym := Z.to_N (((-12-3*Z.of_N P) + 4 - (c - c mod 4)) mod mZ h) in
  let om := lowW Ym h in
  Nat.leb 3 h && (N.of_nat h<=?P) && (c mod 4 =? 3)%Z && (Ym mod 4 =? 0)%N &&
  match tail3 om with
  | Some u =>
    match okS (wIn u), okS (wOut u) with
    | Some (_, s1), Some (_, s2) => ((P - N.of_nat h) <=? s1)%N && ((P - N.of_nat h) <=? s2)%N
    | _, _ => false
    end
  | None => false
  end.
Definition merge_number (p:N) (k0 jw : nat) (dm : N) : bool :=
  let M := p4 (S (S jw)) in
  let xm := (M - dm) mod M in
  Nat.leb 2 k0 && Nat.leb k0 jw && (N.of_nat (2*k0+jw+2)<=?p) && (4 * (2*p+1) + 7 <=? p4 k0)
  && (dm mod 4 =? 0) && negb (dm =? 0)
  && (okb (lowW xm (S jw)) && (Tv (lowW xm (S jw)) + 4*(p+1)+7<=?4^N.of_nat (S (S jw))))
  && negb ((xm / p4 jw) mod 4 =? 3) && okb (lowW (4 * xm) (jw + 1)).
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Definition high_size ka := 184*((lin3e93_sweep.p4 ka-1)/3)+48.
Definition high_test ka i t h :=
 let P:=high_size ka in let c:=upper_res ka i t (S h) in
 (land_number (Z.to_N P) h c,
 merge_number (Z.to_N P) (ka+5) h (Z.to_N ((12*P+16+4*c) mod (lin3e93_sweep.p4 (S (S h)))))).
