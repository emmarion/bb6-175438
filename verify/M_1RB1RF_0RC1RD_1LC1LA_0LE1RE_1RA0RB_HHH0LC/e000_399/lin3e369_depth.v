From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e228_free lin3e228_loop lin3e227_relay lin3e223_cycle.
Import ListNotations.
From L3 Require Import lin3e255_clock lin3e255_tick lin3e223_place lin3e224_margin lin3e221_loop lin3e228_capacity lin3e255_run lin3e221_next lin3e255_depth lin3e83_law lin3e36_res lin3e36_resK lin3e35_kap lin3e137_cnt lin3e368_origin lin3e369_relay.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma window_both ka irr k i t j :
 i0K ka+4<=firstIndex irr k -> relayIndex irr k i ->
 window ka i t j -> fitsK ka (pairBase ka irr k+10).
Proof.
 intros I H (_ & J & B). unfold fitsK,pairBase,PbK.
 unfold relayIndex in H. unfold margin,smallIndex,pK in B. lia.
Qed.
Definition TowerBoth n irr k i t l Rt ds ss c :=
 let ka:=level n in
 TInv ds ss /\
 (match ss with []=>False | s::_=>Aligned ka i t s end) /\
 RelayAt n irr k i t l (denZ (upperP ka) (zoneT ds ss []) Rt) c.
Lemma base_both n irr k i t l Rt a b e tail ss ss' c j :
 let ka:=level n in let ds:=root ka a b e::tail in
 TowD ds -> tick ds (balanceAt ka i t) ss ss' ->
 window ka i t j -> 2*fourMore k<=cntA (S n) irr ->
 TowerBoth n irr k i t l Rt ds ss c ->
 phase ss'=S (phase ss) /\ exists dst, c -[tm]->+ dst /\
 TowerBoth n irr (fourMore k) (nextEight i) (twoExtra t) l Rt ds ss' dst.
Proof.
 intros ka ds D E W J (T & Al & R).
 destruct ss as [|s u];[contradiction|].
 destruct (tick_phase _ _ _ _ _ _ _ _ E) as (Clock & _ & Ne).
 destruct ss' as [|s' u'];[contradiction|].
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (window_checks _ _ _ _ K W) as H.
 pose proof (window_both _ _ _ _ _ _ (proj1 R) (proj1 (proj2 (proj2 R))) W) as F.
 assert (B:checkAt ka (nextEight i) (twoExtra t)).
 { unfold nextEight,twoExtra. replace (S (S t)) with (t+2*1) by lia.
   exact (H 1 ltac:(destruct W as (_ & X & _);lia)). }
 assert (M:gates ka (nextEight (nextEight i)) (twoExtra (twoExtra t))).
 { replace (nextEight (nextEight i)) with (i+8*2) by (unfold nextEight;lia).
   replace (twoExtra (twoExtra t)) with (t+2*2) by (unfold twoExtra;lia).
   exact (proj1 (H 2 (proj1 (proj2 W)))). }
 pose proof (fun X:BinNums.N=>upT_ok closedTop ds (upperP ka) D eq_refl ltac:(intros;discriminate)
   _ _ _ _ _ _ _ (token_independent _ _ _ _ _ _ X E) T (proj2 Al)) as A.
 destruct (A 0%N) as (_ & T' & _ & Head & _).
 pose proof (align_next _ _ _ _ K (proj1 (proj2 (proj2 (proj2 R)))) B (proj1 T') Head) as U.
 assert (Z0:upperStep ka i t (zoneT ds (s::u) []) (zoneT ds (s'::u') [])).
 { intros x y _. exact (proj1 (A (bigToken x y))). }
 destruct (relay_both n irr k i t _ l _ _ Rt c J F (le_n _) M Z0 R)
    as (mid & dst & w & _ & P & Q & Next).
 split;[exact Clock|]. exists dst.
 exact (conj (progress_trans _ _ _ _ P Q) (conj T' (conj U Next))).
Qed.
Definition DepthBoth d :=
 let q:=turns d in
 forall n irr k i t l Rt a b e tail ss ss' c j,
 let ka:=level n in let ds:=root ka a b e::tail in
 TowD ds -> 2<=j -> window ka i t (q-1+j) -> 2*(k+4*q)<=cntA (S n) irr ->
 path q ds ka i t ss=Some ss' ->
 TowerBoth n irr k i t l Rt ds ss c ->
 phase ss'=phase ss+q /\
 exists dst, c -[tm]->+ dst /\
 TowerBoth n irr (k+4*q) (i+8*q) (t+2*q) l Rt ds ss' dst.
Lemma both_three : DepthBoth 3.
Proof.
 unfold DepthBoth. change (turns 3) with 1. cbv zeta.
 intros n irr k i t l Rt a b e tail ss ss' c j D A W J E H.
 apply path_one in E.
 replace (k+4*1) with (fourMore k) in J |- * by (unfold fourMore;lia).
 replace (t+2*1) with (twoExtra t) by (unfold twoExtra;lia).
 rewrite Nat.add_1_r. exact (base_both n irr k i t l Rt a b e tail ss ss' c j D E W J H).
Qed.
Theorem both_successor d : 3<=d -> DepthBoth d -> DepthBoth (S d).
Proof.
 intros D IH. unfold DepthBoth in *. rewrite double_turns by exact D.
 set (q:=turns d) in *. cbv zeta in IH |- *. assert (P:0<q) by (unfold q,turns;(pose proof (Nat.pow_nonzero 2 (d-3) ltac:(lia));lia)).
 intros n irr k i t l Rt a b e tail ss ss' c j T A W J E H.
 apply path_split in E. destruct E as (mid & E1 & E2).
 assert (W1:window (level n) i t (q-1+j)) by (eapply window_shrink;[exact W|lia|lia]).
 assert (W2:window (level n) (i+8*q) (t+2*q) (q-1+j)).
 { apply window_tail;[replace (q+(q-1+j)) with (q+q-1+j) by lia;exact W|lia]. }
 destruct (IH n irr k i t l Rt a b e tail ss mid c j T A W1 ltac:(lia) E1 H)
   as (C1 & c1 & P1 & H1).
 destruct (IH n irr (k+4*q) (i+8*q) (t+2*q) l Rt a b e tail mid ss' c1 j T A W2
    ltac:(lia) E2 H1) as (C2 & dst & P2 & H2).
 split;[lia|]. exists dst. split;[exact (progress_trans _ _ _ _ P1 P2)|].
 replace (k+4*(q+q)) with (k+4*q+4*q) by lia.
 replace (i+8*(q+q)) with (i+8*q+8*q) by lia.
 replace (t+2*(q+q)) with (t+2*q+2*q) by lia. exact H2.
Qed.
Theorem depth_both d : 3<=d -> DepthBoth d.
Proof. intro D. induction D;[exact both_three|apply both_successor;assumption]. Qed.
