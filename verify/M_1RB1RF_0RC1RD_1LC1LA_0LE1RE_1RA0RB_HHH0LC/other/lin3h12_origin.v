From L3 Require lin3b1_jump lin3e20_zone lin3e221_loop lin3e223_place lin3e224_rear lin3e227_relay lin3e230_enter lin3e526_path lin3e9_unit lin3h05_origin lin3h07_all lin3h07_shift lin3h08_path.
From Coq Require Import Bool.
From L3 Require Import lin3b1_jump.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e221_loop lin3e223_place lin3e227_relay lin3e20_zone lin3h08_path lin3e526_path lin3h07_shift lin3h07_all lin3h05_origin lin3e224_rear lin3e230_enter lin3e9_unit.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Lemma open_upO o n Fb R Q z c :
 let ka:=level n in let i:=indexO o Q in let t:=countO o Q in
 freeAtO o n Fb R Q z c ->
 exists u x Y, carryData ka (i+8) (S (S t)) u x /\
 (u<=2*LpN (S (upperP ka)))%N /\
 (Z.of_N Y-Z.of_N (bOf (S (upperP ka)) u)=balanceAt ka i t)%Z /\
 c=upAt (upperP ka) (freeLeftO o n Fb Q) u x Y (denZ (upperP ka) z R).
Proof.
 destruct o;intros ka i t.
 - rewrite free_true,left_true. unfold i,t. rewrite index_true,count_true.
   exact (open_upT n Fb R Q z c).
 - rewrite free_regular,left_regular. unfold i,t. rewrite index_regular,count_regular.
   exact (free_up n Fb R Q z c).
Qed.
Local Opaque lin3e577_tick.goesUp roomAtO lin3e93_sweep.p4.
