From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3s7_blk lin3e19_can.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e28_cert.
Local Open Scope N_scope.
Definition wquick (n:N) (k0 j k : nat) (y : N) : bool :=
  let M := p4 (S j) in
  let ea := (M - (2 * y + 2) mod M) mod M in let eb := (4 * ea + 8) mod M in
  Nat.leb 1 k0 && Nat.leb k0 j && (N.of_nat (2 * k0 + j + 2)<=?n) && (8 * n + 7 <=? p4 k0)
  && (okb (lowW ea j) && (Tv (lowW ea j) + 4*n+7 <=? 4^N.of_nat (S j))) && (okb (lowW eb j) && (Tv (lowW eb j) + 8*n+7 <=? 4^N.of_nat (S j)))
  && (if y mod 4 =? 3 then
        let yl := (y + 1) mod M in (okb (lowW yl j) && (Tv (lowW yl j) + 4*n+7 <=? 4^N.of_nat (S j))) && head1B k (lowW yl j) (8 * n)
      else
        let yl := (y + 3) mod M in
        (y mod 256 =? 189) && Nat.leb 3 j && (okb (lowW yl j) && (Tv (lowW yl j) + 4*n+7 <=? 4^N.of_nat (S j))) && w3B (4 * n) (lowW (y - 1) j)).
Lemma numeric_width n k j t y : winC n k j t y=wquick (N.of_nat n) k j t y.
Proof.
 unfold winC,wquick.
 replace (Nat.leb (2*k+j+2) n) with (N.of_nat (2*k+j+2)<=?N.of_nat n).
 - reflexivity.
 - destruct (Nat.leb _ _) eqn:A;symmetry.
   + apply Nat.leb_le in A. symmetry. apply N.leb_le. lia.
   + apply Nat.leb_gt in A. symmetry. apply N.leb_gt. lia.
Qed.
