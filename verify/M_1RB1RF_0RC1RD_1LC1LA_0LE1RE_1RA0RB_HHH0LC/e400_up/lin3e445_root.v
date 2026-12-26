From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e20_zone lin3e30_carry lin3e257_gate.
Import ListNotations.
From L3 Require Import lin3e223_cycle lin3e228_free lin3e223_place lin3e227_relay lin3e221_loop lin3e259_block lin3e257_measured lin3e36_resK lin3e443_wide lin3e368_origin lin3e369_relay lin3e374_dates lin3e137_cnt.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition RootBoth n irr l v A Q b c :=
 let ka:=level n in let r:=remB ka irr A Q in
 exists Rt, ready_prefix (lowD ka v) r b Rt /\
 RelayAt n irr (pairsB irr A Q) (indexB irr A Q) (waitB irr A Q) l (den Rt 0inf) c.
Definition root_budget n irr A Q :=
 let ka:=level n in
 2*pairsB irr A (Q+1)<=cntA (S n) irr /\
 fitsK ka (pairBase ka irr (pairsB irr A Q)+10) /\
 gates ka (indexB irr A (Q+2)) (waitB irr A (Q+2)).
Local Opaque balanceAt ready_prefix.
Theorem root_action n irr l v A Q c Rt pre post b :
 let ka:=level n in let d:=lowD ka v in let r:=remB ka irr A Q in
 2<=A -> root_budget n irr A Q ->
 RelayAt n irr (pairsB irr A Q) (indexB irr A Q) (waitB irr A Q) l (denZ (dP d) pre Rt) c ->
 (forall X, AscV (dP d) X r pre (Z.to_N X) post) ->
 ready_prefix d (scaleR d r) b (runsZ (dP d) post Rt) ->
 exists dst, c -[tm]->+ dst /\ RootBoth n irr l v A (Q+1) b dst.
Proof.
 intros ka d r B [U [F G]] H Act P.
 set (i:=indexB irr A Q) in *. set (t:=waitB irr A Q) in *. set (k:=pairsB irr A Q) in *.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (C:pairsB irr A (Q+1)=fourMore k) by (unfold k,pairsB,pairsAt,fourMore;lia).
 assert (I1:indexB irr A (Q+1)=nextEight i) by (unfold i,indexB,indexAt,pairsAt,nextEight;lia).
 assert (T1:waitB irr A (Q+1)=twoExtra t) by (unfold t,waitB,waitingAt,twoExtra;lia).
 replace (indexB irr A (Q+2)) with (nextEight (nextEight i)) in G by (unfold i,indexB,indexAt,pairsAt,nextEight;lia).
 replace (waitB irr A (Q+2)) with (twoExtra (twoExtra t)) in G by (unfold t,waitB,waitingAt,twoExtra;lia).
 rewrite C in U.
 assert (Step:upperStep ka i t pre post).
 { intros a b0 _. specialize (Act (Z.of_N (bigToken a b0))). rewrite N2Z.id in Act. exact Act. }
 pose proof (proj1 (proj2 (proj2 (proj2 H)))) as Now.
 destruct (relay_both n irr k i t _ l _ _ Rt c U F (le_n _) G Step H)
   as (mid & dst & w & _ & Path & Run & End).
 exists dst. split;[exact (progress_trans _ _ _ _ Path Run)|].
 unfold RootBoth,remB. cbv zeta. rewrite C,I1,T1. fold ka.
 exists (runsZ (dP d) post Rt). split;[|exact End].
 rewrite (next_value _ _ _ K Now). exact P.
Qed.
