From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e255_tick.
Import ListNotations.
From L3 Require Import lin3e263_age lin3e258_scale lin3e263_scheme lin3e263_rule lin3e273_row lin3e259_block lin3e273_action lin3e255_base lin3e223_cycle lin3e221_loop lin3e228_capacity lin3e228_free lin3e228_loop lin3e227_relay lin3e223_place lin3e38_k2 lin3e263_live.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma base_action n N k i t l Rt a b e tail s u ss' c j :
 let ka:=level n in let ds:=root ka a b e::tail in
 TowD ds -> acts (root ka a b e) tail (balanceAt ka i t) s u ss' ->
 window ka i t j -> 2*fourMore k<=N ->
 TowerAt n N k i t l Rt ds (s::u) c ->
 exists dst, c -[tm]->+ dst /\
 TowerAt n N (fourMore k) (nextEight i) (twoExtra t) l Rt ds ss' dst.
Proof.
 intros ka ds D E W J (T & Al & R).
 destruct (E D T (proj2 Al)) as (T' & (s' & u' & -> & Head) & A).
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (window_checks _ _ _ _ K W) as H.
 pose proof (window_fits _ _ _ _ _ (proj1 R) (proj1 (proj2 (proj2 R))) W) as F.
 assert (B:checkAt ka (nextEight i) (twoExtra t)).
 { unfold nextEight,twoExtra. replace (S (S t)) with (t+2*1) by lia.
   exact (H 1 ltac:(destruct W as (_ & X & _);lia)). }
 assert (M:gates ka (nextEight (nextEight i)) (twoExtra (twoExtra t))).
 { replace (nextEight (nextEight i)) with (i+8*2) by (unfold nextEight;lia).
   replace (twoExtra (twoExtra t)) with (t+2*2) by (unfold twoExtra;lia).
   exact (proj1 (H 2 (proj1 (proj2 W)))). }
 pose proof (align_next _ _ _ _ K (proj1 (proj2 (proj2 (proj2 R)))) B (proj1 T') Head) as U.
 assert (Z0:upperStep ka i t (zoneT ds (s::u) []) (zoneT ds (s'::u') [])).
 { intros x y _. exact (A (bigToken x y)). }
 destruct (relay_step n N k i t _ l _ _ Rt c J F (le_n _) M Z0 R)
    as (mid & dst & w & _ & P & Q & Next).
 exists dst.
 exact (conj (progress_trans _ _ _ _ P Q) (conj T' (conj U Next))).
Qed.
Local Opaque buildAt timed TInv Aligned balanceAt extra permitted topAfter.
Theorem live_action n N l Rt a b w tail e A h skip Q top c j :
 let ka:=level n in let ds:=root ka a b w::tail in let mode:=established A h skip in
 let r:=currentR ka A Q in let larger:=ds++extra ds e mode Q in
 2<=A -> TowD larger -> window ka (indexAt A Q) (waitingAt A Q) j ->
 2*pairsAt A (Q+1)<=N -> permitted ds e mode Q r top ->
 LiveInv n N l Rt ds A h skip Q top c ->
 2*pairsAt A (Q+1)=2*pairsAt A Q+8 /\
 exists dst, c -[tm]->+ dst /\
 LiveInv n N l Rt larger A h skip (Q+1) (topAfter ds e mode Q r top) dst.
Proof.
 intros ka ds mode r larger B D W J C H.
 assert (K:fixedClass (root ka a b w)) by exact (hres2_K ka ltac:(unfold ka,level;lia)).
 assert (P:pairsAt A (Q+1)=fourMore (pairsAt A Q)) by (unfold pairsAt,fourMore;lia).
 assert (I1:indexAt A (Q+1)=nextEight (indexAt A Q)) by (unfold indexAt,pairsAt,nextEight;lia).
 assert (T1:waitingAt A (Q+1)=twoExtra (waitingAt A Q)) by (unfold waitingAt,twoExtra;lia).
 split;[unfold pairsAt;lia|]. rewrite P in J.
 unfold LiveInv in H. fold ka mode r in H.
 set (ss:=buildAt ds mode Q r top) in H. destruct H as (X & U).
 destruct (extra_tower _ _ _ _ _ _ _ ds ss e mode Q top _ D X U) as (D0 & V).
 destruct ss as [|s t];[exact (False_rect _ (proj1 (proj2 U)))|].
 assert (F:Firstd (root ka a b w) r (rsOf s)) by exact (proj2 (proj1 (proj2 U))).
 destruct (timed_action (root ka a b w) tail e mode Q r top s t D0 K (proj1 U) F X C)
    as (out & Y & Z0).
 destruct (base_action n N (pairsAt A Q) (indexAt A Q) (waitingAt A Q) l Rt
    a b w (tail++extra ds e mode Q) s t out c j D Y W J V) as (dst & Path & R).
 exists dst. split;[exact Path|].
 refine (enter_live n N l Rt a b w (tail++extra ds e mode Q) out A h skip (Q+1) _ dst D Z0 _).
 rewrite P,I1,T1. exact R.
Qed.
