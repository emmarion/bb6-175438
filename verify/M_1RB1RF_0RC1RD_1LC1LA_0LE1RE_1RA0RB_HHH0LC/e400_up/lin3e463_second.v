From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e137_cnt lin3e221_blocks lin3e221_full lin3e221_loop lin3e223_place lin3e259_block lin3e368_origin lin3e36_resK lin3e374_dates lin3e445_loop lin3e447_gate lin3e448_cross lin3e460_action lin3e463_action lin3e463_keep lin3e93_sweep lin3r_rules.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e223_place lin3e221_loop lin3e259_block lin3e36_resK lin3e374_dates lin3e137_cnt lin3e445_loop lin3e221_blocks lin3e221_full lin3e448_cross lin3e447_gate lin3e368_origin lin3e460_action lin3e463_action lin3e463_keep lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition recorded (Saved:list run -> Prop) n irr l A Q k i t dst :=
 let ka:=level n in let w:=chosen ka irr A Q in
 arrival_data ka i t /\ enables ka i t /\ ~mergeOK ka i t /\
 exists R, Saved R /\
 (2*p4 (upperP ka)<=Z.of_nat w)%Z /\
 dst=before_merge ka i t w (restAt ka irr (cntA (S n) irr) k l) (den R 0inf).
Local Opaque lin3e443_wide.ready_prefix remB arrival_data before_merge.
Theorem record_second (Saved:list run -> Prop) n irr l v A Q (b:nat->nat) T0 c :
 let j:=b (Q+1) in
 let ka:=level n in let k:=pairsB irr A Q in let i:=indexB irr A (Q+2) in let t:=waitB irr A (Q+2) in
 2<=A -> 0<j<=b Q -> root_price ka irr v A Q j ->
 2*pairsB irr A (Q+1)<=cntA (S n) irr -> fitsK ka (pairBase ka irr k+10) ->
 second_limit ka i t -> CloseBoth Saved ka irr v A Q b T0 -> Store n irr l v A Q b T0 c ->
 exists mid dst,c -[tm]->+ mid /\ record_slot Saved n irr l A Q mid /\ mid -[tm]->+ dst /\
 recorded Saved n irr l A Q (S (S k)) (i+2) (S t) dst.
Proof.
 intros j ka k i t B J P U F [G [H [Z _]]] Close R.
 destruct (record_turn Saved n irr l v A Q c b T0 B J (conj U (conj F (proj1 G))) P Close R)
   as (mid & Run & First).
 exists mid. destruct First as (Rt & Pay & W & Inv). set (w:=chosen ka irr A Q). fold ka k t w in Inv.
 assert (Ix:firstIndex irr (S k)=i+2).
 { unfold firstIndex,k,pairsB,i,indexB,indexAt,pairsAt. destruct irr;unfold origin;lia. }
 assert (Len:2*S (S k)<=cntA (S n) irr).
 { unfold k,pairsB,pairsAt in *. lia. }
 assert (Fit:pairBase ka irr (S k)+4<=pairBase ka irr k+10).
 { unfold pairBase,firstIndex;lia. }
 rewrite <-Ix in H.
 destruct (cross_placed n irr (S k) (S t) w l _ mid _ Len F Fit H Inv) as [M T].
 rewrite Ix in M,T,H. eexists. split;[exact Run|]. split.
 - exists Rt. exact (conj Pay (conj W Inv)).
 - split;[exact T|]. split;[exact M|]. split;[exact H|]. split;[exact Z|].
   exists Rt. exact (conj Pay (conj W eq_refl)).
Qed.
