From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_loop lin3e36_res lin3e92_inv lin3e83_law lin3e108_l1s.
Import ListNotations.
From L3 Require Import lin3e37_lean lin3e137_cnt lin3e368_origin lin3e451_pairs lin3e478_moves lin3e705_price lin3e705_trail lin3e705_end lin3f01_tight.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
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
 intros k i A T X N E Y Fits Pay Start.
 unfold headFits in Fits. fold k in Fits.
 set (m:=S n) in *. set (u:=turnsLeft m h) in *.
 assert (K:3<=k) by (unfold k,level;lia).
 assert (M:m+3=k) by (unfold m,k,level;lia).
 destruct (turns_spec m h N) as (U & L). fold u in U,L.
 assert (Z:cntA m false=i0K k+a+2*u+leftCount m)
   by (unfold firstIndex,origin in X;lia).
 pose proof (align_last m i u ltac:(unfold i;lia)) as H. rewrite M in H.
 destruct (seed_cases m) as (B & D). rewrite M in D.
 pose proof (fits_end m a u A ltac:(rewrite M;exact Z)) as F. rewrite M in F.
 assert (UU:turnsLeft m h=u) by reflexivity. destruct u as [|v];[lia|].
 replace (S v-1) with v in Fits by lia.
 pose proof (count_tight k i t _ _ v B D E H Y) as J.
 assert (Exp:expOK i (t+1)) by (unfold expOK in *;lia).
 pose proof (tight_ready k _ _ v i t g K B D J Fits H Exp Pay) as Ok.
 unfold restAt in Start. rewrite X,L in Start.
 replace (2*h+2*S v+leftCount m-2*h) with (2*S v+leftCount m) in Start by lia.
 rewrite (pair_suffix k l (S v) a (leftCount m) K) in Start.
 pose proof (plan_length k (tailOffset m) v) as Len.
 rewrite <-Len in Start.
 destruct (trl_era k _ K F (plan k (tailOffset m) v) a t g [] R _ c A
    ltac:(rewrite Len;lia) Exp Ok Start) as (dst & Run & End).
 rewrite Len in End.
 rewrite (last_count _ _ _ _ _ B D) in End.
 exists dst. split;[exact Run|]. unfold tailAt. fold m k i.
 replace (turnsLeft m h) with (S v) by lia. replace (S v-1) with v by lia.
 exact End.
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
Lemma head_cases n h a t :
 let k:=level n in let i:=i0K k+(a-2) in
 4<=a -> 1<=t -> firstIndex false h=i0K k+a -> 2*h+4<=cntA (S n) false ->
 expOK i (2+t) ->
 ((2^pK k<=1280*Yq k i (1+t))%Z \/ (4*2^pK k<=3840*Yq k i (2+t))%Z) ->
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
 - exact (room_full k i t _ _ v B D E H Y).
Qed.
