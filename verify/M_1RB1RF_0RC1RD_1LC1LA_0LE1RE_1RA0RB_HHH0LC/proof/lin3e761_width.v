From L3 Require Import d26_to_e65_const e395_to_e761_measure e56_to_e57_ev e72_to_e76_stop.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
Import lin3e56_memo lin3e72_ind lin3e395_band lin3e761_measure.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lp seqL lin3e35_kap.P0K lin3e65_const.aL.
Lemma absorb_width n : 0<=n ->
 65536*16^n+64*4^n+100*n+256+32*4^(2*n+3)+2*10^30*(4^n)^4
 <=4^(4*n+60).
Proof.
 intro N.
 assert (A:n<4^n) by (apply Z.pow_gt_lin_r;lia).
 assert (B:4^n<=4^(4*n)) by (apply Z.pow_le_mono_r;lia).
 assert (C:16^n<=4^(4*n)).
 { change 16 with (4^2). rewrite <-Z.pow_mul_r by lia. apply Z.pow_le_mono_r;lia. }
 rewrite <-Z.pow_mul_r by lia. rewrite (Z.mul_comm n 4).
 rewrite (Z.pow_add_r 4 (4*n) 60), (Z.pow_add_r 4 (2*n) 3) by lia.
 assert (D:4^(2*n)<=4^(4*n)) by (apply Z.pow_le_mono_r;lia).
 set (w:=4^(4*n)) in *. set (v:=4^(2*n)) in *. set (u:=4^n) in *. set (q:=16^n) in *.
 clearbody w v u q. lia.
Qed.
Theorem odd_width m fb : Nat.even m=true ->
 initial_width m fb<=4^(4*Z.of_nat (lp (seqL m))+60).
Proof.
 intro E. refine (Z.le_trans _ _ _ (width_parts m fb E) _).
 cbv zeta. rewrite Nat2Z.inj_add,Nat2Z.inj_mul.
 apply absorb_width. lia.
Qed.
