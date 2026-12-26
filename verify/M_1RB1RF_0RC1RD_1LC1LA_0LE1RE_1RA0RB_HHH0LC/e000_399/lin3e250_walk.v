From BusyCoq Require BB62 Helper.
From L3 Require lin3e36_res.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3b2_rle lin3e9_ret lin3e20_asc lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e227_relay lin3e228_free lin3e229_facts lin3e230_cross lin3e230_loop.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e235_link lin3e236_stack lin3e223_cycle lin3e224_rear lin3e228_loop lin3e38_fin lin3e25_body lin3e249_fall lin3m2_ahalf lin3e38_up lin3c9_glue lin3e9_inv.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Lemma overflow_walk5 l Bs Bs' f a R :
 WOv f *> 0inf=den R 0inf ->
 overflow5 (ls (ls l (btoks Bs)) (btoks Bs')) f a=Walk l (Bs'++Bs) a R.
Proof.
 intro E. unfold overflow5,Walk. rewrite btoks_app,ls_app,E. reflexivity.
Qed.
Lemma suffix5 f : exists R, WOv f *> 0inf=den R 0inf.
Proof. apply Fin_app. unfold Fin. exists (@nil lin3b2_rle.run). reflexivity. Qed.
Lemma return5 n N k i t l st u x Bs a Rt j extra a0 R0 f :
 let ka:=level n in let d:=balanceAt ka i t in
 lin3e36_res.i0K ka+3<=2*k -> i+16=2*k+1 -> 2*fourMore k<=N ->
 window ka i t j -> Aligned ka i t st -> fits ka d st ->
 carryData ka (nextEight i) (twoExtra t) u x ->
 labelsU ka d (rsOf st) u x Bs -> ge2 Bs -> ge2 extra -> (2<=a0)%N ->
 gapsR extra ([S0]^^(N.to_nat (a0-2)) *> den R0 0inf) =
 [S0]^^(N.to_nat (a-2)) *> den Rt 0inf ->
 (B0of (upperP ka) (M2K ka)<=Z.of_N (a-2))%Z ->
 WOv f *> 0inf=den R0 0inf ->
 resumed n N k i t l Rt st a
   (overflow5 (ls (ls (relayLeft ka N k i t l) (btoks Bs)) (btoks extra)) f a0).
Proof.
 intros ka d I E J W A F C L B GE S0a EQ Y R.
 rewrite (overflow_walk5 _ _ _ _ _ R0 R).
 exact (stacked_loop n N k i t l st u x Bs a Rt j extra a0 R0 I E J W A F C L B GE S0a EQ Y).
Qed.
