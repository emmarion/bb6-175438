(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require TM.
From L3 Require Import b2_to_s3_walk c6_to_z09_h2 e137_to_e293_walk e21_to_e196_balance e227_to_e373_lift e37_to_e127_toti e478_to_f03_fits
 e83_to_e105_model e89_to_e701_range.
From L3 Require lin3e705_price lin3v09_head.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3f01_trail.
Import lin3r_rules lin3b2_rle lin3e221_loop lin3e36_res lin3e92_inv lin3e83_law lin3e108_l1s lin3e37_lean lin3e137_cnt lin3e368_origin lin3e451_pairs
 lin3e478_moves lin3e705_price lin3e705_end lin3f01_tight.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition tailAt n l h a t (g:N) (R:list run) dst :=
 let m:=S n in let k:=level n in let r:=leftCount m in
 let u:=turnsLeft m h in let i:=i0K k+(a-2) in
 let ms:=plan k (tailOffset m) (u-1) in
 TrL k (a+2*u) (tailSeed m+1) (trlG k g ms) (trlO k i t g [] ms) R
  (residual k (a+2*u) r l) dst.
Definition headFits n h t :=
 let m:=S n in let k:=level n in
 firstRoom k (tailOffset m) (tailSeed m) (turnsLeft m h-1) t.
Theorem finish_cross n l h a t g R c :
 let k:=level n in let i:=i0K k+(a-2) in
 4<=a -> 1<=t -> firstIndex false h=i0K k+a -> 2*h+4<=cntA (S n) false ->
 expOK i (2+t) -> (2^pK k<=1280*Yq k i (2+t))%Z -> headFits n h t ->
 (L6K k<=g)%N ->
 TrL k a t g [] R (restAt k false (cntA (S n) false) h l) c ->
 exists dst,c -[tm]->* dst /\ tailAt n l h a t g R dst.
Proof.
 intros k i A T X N E Y Fits. exact (lin3v09_head.cross_core false n l h a t g R c A T X N E Y (or_introl Fits)).
Qed.
Lemma head_slack n h a t :
 let k:=level n in let i:=i0K k+(a-2) in
 4<=a -> 1<=t -> firstIndex false h=i0K k+a -> 2*h+4<=cntA (S n) false ->
 expOK i (2+t) -> (2^pK k<=160*Yq k i (2+t))%Z -> headFits n h t.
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
 apply slack_room. unfold firstCount. exact (count_room k i t _ _ v B D T E H Y).
Qed.
End lin3f01_trail.

Module lin3f03_head.
Import lin3e221_loop lin3e36_res lin3e92_inv lin3e83_law lin3e137_cnt lin3e368_origin lin3e705_end lin3f01_tight lin3f01_trail lin3f03_fits.
Local Open Scope Z_scope. Local Open Scope nat_scope.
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
End lin3f03_head.
