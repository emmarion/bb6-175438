From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_loop lin3e36_res lin3e92_inv lin3e83_law.
Import ListNotations.
From L3 Require Import lin3e137_cnt lin3e368_origin lin3e705_end lin3f01_tight lin3f01_trail lin3f03_fits.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma head_four n h a t :
 let k:=level n in let i:=i0K k+(a-2) in
 4<=a -> 1<=t -> firstIndex false h=i0K k+a -> 2*h+4<=cntA (S n) false ->
 expOK i (2+t) ->
 ((2^pK k<=1280*Yq k i (1+t))%Z \/ (2^pK k<=1024*Yq k i (2+t))%Z) ->
 headFits n h t.
Proof.
 intros k i A T X N E Y. unfold headFits. fold k.
 set (m:=S n) in *. set (u:=turnsLeft m h) in *.
 assert (M:m+3=k) by (unfold m,k,level;lia).
 destruct (turns_spec m h N) as (U & L). fold u in U,L.
 assert (Z:cntA m false=i0K k+a+2*u+leftCount m)
   by (unfold firstIndex,origin in X;lia).
 pose proof (align_last m i u ltac:(unfold i;lia)) as H. rewrite M in H.
 destruct (seed_cases m) as (B & D). rewrite M in D.
 destruct u as [|v];[lia|]. replace (S v-1) with v by lia.
 destruct Y as [Y|Y].
 - apply slack_room.
   assert (E1:expOK i (2+(t-1))) by (unfold expOK in *;lia).
   replace (1+t) with (2+(t-1)) in Y by lia.
   pose proof (count_tight k i (t-1) _ _ v B D E1 H Y). lia.
 - exact (room_fits k i t _ _ v B D E H Y).
Qed.
