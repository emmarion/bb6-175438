From BusyCoq Require BB62 Helper.
From L3 Require lin3e36_res lin3w_wipe.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3b2_rle lin3e9_inv lin3e9_ret lin3e20_asc.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e223_place lin3e227_relay lin3e228_free lin3e228_loop lin3e229_facts lin3e230_cross lin3e230_loop.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_cycle lin3e224_rear lin3e241_size lin3e197_span lin3e242_fall lin3e227_above lin3e34_tr lin3e38_fin lin3e25_body lin3e235_link lin3e236_stack.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma exit_walk e y b l Bs a r : Fin r ->
 exists Rt R0, savedRear y (lin3e197_span.behind e b r)=den Rt 0inf /\
 gapsR [N.of_nat y;a] ([S0]^^(N.to_nat (2-2)) *> den R0 0inf)=
   [S0]^^(N.to_nat (a-2)) *> den Rt 0inf /\
 exit4 e (ls (ls l (btoks Bs)) (btoks [a])) y b r =
   Walk l ([N.of_nat y;a]++Bs) 2 R0.
Proof.
 intro H.
 assert (B:Fin (lin3e197_span.behind e b r)).
 { unfold lin3e197_span.behind. apply Fin_pow. apply Fin_trainR.
   apply Fin_app. apply Fin_pow. apply Fin_app. apply Fin_pow. exact H. }
 assert (S0a:Fin (savedRear y (lin3e197_span.behind e b r))).
 { unfold savedRear. apply Fin_app. apply Fin_pow. apply Fin_app. exact B. }
 destruct S0a as (Rt & U). destruct B as (R0 & V).
 exists Rt,R0. split;[exact U|]. split.
 - rewrite <-U,<-V. unfold savedRear. cbn [gapsR].
   replace (N.to_nat (N.of_nat y-2)) with (y-2) by lia. reflexivity.
 - unfold exit4,Walk,lin3w_wipe.CHr. rewrite <-V,btoks_app.
   change (btoks [N.of_nat y;a]) with [2;N.to_nat (N.of_nat y);2;N.to_nat a].
   rewrite Nat2N.id. reflexivity.
Qed.
Lemma return4 n N k i t l st u x Bs a y b r j :
 let ka:=level n in let d:=balanceAt ka i t in
 let c:=exit4 (odd4 n) (ls (ls (relayLeft ka N k i t l) (btoks Bs)) (btoks [a])) y b r in
 lin3e36_res.i0K ka+3<=2*k -> i+16=2*k+1 -> 2*fourMore k<=N ->
 lin3e228_loop.window ka i t j -> Aligned ka i t st -> fits ka d st ->
 carryData ka (nextEight i) (twoExtra t) u x ->
 labelsU ka d (rsOf st) u x Bs -> ge2 Bs -> (2<=a)%N -> 2<=y ->
 (B0of (upperP ka) (M2K ka)<=Z.of_N (a-2))%Z -> Fin r ->
 exists Rt, savedRear y (lin3e197_span.behind (odd4 n) b r)=den Rt 0inf /\
 resumed n N k i t l Rt st a c.
Proof.
 intros ka d c I J K W A F C L T B Y V H.
 destruct (exit_walk (odd4 n) y b (relayLeft ka N k i t l) Bs a r H)
   as (Rt & R0 & U & E & G).
 exists Rt. split;[exact U|]. unfold c. rewrite G.
 assert (D:ge2 [N.of_nat y;a]) by (repeat constructor;lia).
 exact (stacked_loop n N k i t l st u x Bs a Rt j [N.of_nat y;a] 2 R0
    I J K W A F C L T D (N.le_refl _) E V).
Qed.
