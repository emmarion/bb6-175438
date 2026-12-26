From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_loop lin3e36_res lin3e92_inv lin3e83_law lin3e108_l1s.
Import ListNotations.
From L3 Require Import lin3e37_lean lin3e137_cnt lin3e368_origin lin3e451_pairs lin3e478_moves lin3e705_price lin3e705_trail lin3e705_end lin3e706_single.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition lastWith n l h a t g R dst :=
 let m:=S n in let k:=level n in let r:=leftCount m in
 let u:=turnsLeft m h in let i:=i0K k+(a-2) in
 let ms:=finalPlan n h in
 TrL k (a+2*u) (tailSeed m+1) (trlG k g ms) (trlO k i t g [] ms) R
  (residual k (a+2*u) r l) dst.
Theorem keep_trail n l h a t c g R :
 let k:=level n in let i:=i0K k+(a-2) in
 4<=a -> 1<=t -> firstIndex false h=i0K k+a -> 2*h+4<=cntA (S n) false ->
 expOK i (2+t) -> (2^pK k<=160*Yq k i (2+t))%Z ->
 (L6K k<=g)%N -> TrL k a t g [] R (restAt k false (cntA (S n) false) h l) c ->
 exists dst,c -[tm]->* dst /\ lastWith n l h a t g R dst.
Proof.
 intros k i A T X N E Y Pay Start.
 set (m:=S n) in *. set (u:=turnsLeft m h).
 assert (K:3<=k) by (unfold k,level;lia).
 assert (M:m+3=k) by (unfold m,k,level;lia).
 destruct (turns_spec m h N) as (U & L). fold u in U,L.
 assert (Z:cntA m false=i0K k+a+2*u+leftCount m)
   by (unfold firstIndex,origin in X;lia).
 pose proof (align_last m i u ltac:(unfold i;lia)) as H. rewrite M in H.
 destruct (seed_cases m) as (B & D). rewrite M in D.
 pose proof (fits_end m a u A ltac:(rewrite M;exact Z)) as F. rewrite M in F.
 assert (UU:turnsLeft m h=u) by reflexivity. destruct u as [|v];[lia|].
 pose proof (count_room k i t _ _ v B D T E H Y) as J.
 assert (Exp:expOK i (t+1)) by (unfold expOK in *;lia).
 unfold restAt in Start. fold k in Start. rewrite X,L in Start.
 replace (2*h+2*S v+leftCount m-2*h) with (2*S v+leftCount m) in Start by lia.
 rewrite (pair_suffix k l (S v) a (leftCount m) K) in Start.
 destruct (schedule_run k _ _ _ v a t g [] R _ c K F A ltac:(lia) B D J H Exp Pay Start)
   as (dst & Run & End).
 rewrite (last_count _ _ _ _ _ B D) in End.
 exists dst. split;[exact Run|]. unfold lastWith,finalPlan. fold m k i.
 replace (turnsLeft m h) with (S v) by lia. replace (S v-1) with v by lia.
 exact End.
Qed.
