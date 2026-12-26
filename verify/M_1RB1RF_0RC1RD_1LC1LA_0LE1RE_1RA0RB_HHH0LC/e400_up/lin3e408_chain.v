From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3b2_rle lin3c3_marker lin3e203_ret lin3e221_loop lin3e245_window lin3e255_run lin3e262_seed lin3e267_law lin3e272_lift lin3e273_local lin3e359_return lin3e368_opening lin3e372_entry lin3e374_dates lin3e380_budget lin3e386_fund lin3e388_link lin3e389_date lin3e390_depth lin3e390_edge lin3e390_guard lin3e391_column lin3e391_credit lin3e391_front lin3e391_range lin3e391_test lin3e392_block lin3e392_tune lin3e393_last lin3e393_stop lin3e398_chain lin3e407_stack lin3e408_date lin3e408_train lin3e93_sweep lin3r_rules.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3c3_marker.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_loop lin3e262_seed lin3e368_opening lin3e380_budget lin3e386_fund.
Import ListNotations.
From L3 Require Import lin3e390_depth lin3e203_ret lin3e359_return lin3e245_window lin3e255_run lin3e374_dates lin3e372_entry lin3e388_link lin3e389_date lin3e390_edge lin3e390_guard lin3e391_range lin3e391_credit lin3e391_front lin3e391_test lin3e267_law lin3e272_lift lin3e273_local lin3e391_column lin3e392_tune lin3e392_block lin3e393_stop lin3e393_last lin3e408_date lin3e398_chain lin3e408_train lin3e407_stack lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition fundedEnd_tag n k tail lim chunks idx wait :=
 let ka:=level n in let irr:=branch n in let e:=returnSize n in
 let D:=highTable ka in let ds:=threeD ka 3 in
 let r:=remB ka irr 8 111 in
 chunks=2*pairsB irr 8 111 /\ idx=indexB irr 8 111 /\ wait=waitB irr 8 111 /\
 first_request ds (D 3) highMode 48 63 /\
 exists l R y b dst,
 let out:=outputB 2 D ka irr highMode 8 48 (empty_fields y) 63 in
 mk6 *> trainE e b tail=den R 0inf /\
 (p4 (S e)<=Z.of_nat y<=16*p4 e /\ tagged lim (power e) b)%Z /\
 short_column 2 D highMode 111 r e out /\
 payable (tuned ka k) (column_input 2 D highMode 111 r) out /\
 c0 -[tm]->+ dst /\ at_request n irr l R ds 8 highMode 111 out dst.
Local Opaque lin3e283_scheme.rows_at lin3e283_scheme.scheduled lin3e41_tow.TInv lin3e227_relay.balanceAt outputB short_column.
Theorem from_funded_tag n k tail lim :
 let ka:=level n in let irr:=branch n in
 1<=n -> branch n=false -> initialTests n -> lifts3 ka 3 ->
 frozenLifts (contactWidth ka) (ka+9) k (target ka 1) ->
 afterShort_tag n tail lim (2*pairsB irr 8 48) (indexB irr 8 48) (waitB irr 8 48) ->
 fundedEnd_tag n k tail lim (2*pairsB irr 8 111) (indexB irr 8 111) (waitB irr 8 111).
Proof.
 intros ka irr N Br Test Lift Gate (l & Rt & ts & w & xs & b & v & h & f & src &
    (a & g & R & -> & Info & Pre & Rear & Low & Val & Far & EqG) & Bill & Ok & Sync &
    Len & Size & _ & _ & _ & _ & Run & Pair & _).
 rewrite Nat.mul_comm,Nat.div_mul in Pair by lia.
 assert (X:xs<>[]) by (intro E;rewrite E in Size;discriminate).
 pose proof (attach n irr _ _ _ l R ts w xs b v a _ src 3 X Sync Ok Pre Pair) as Start.
 pose proof (early_clock n irr l R ts w xs (N.to_nat b) a src Len Size Start) as Date.
 pose proof (window_shrink _ _ _ _ 75 (long_window n N Test) ltac:(lia) ltac:(lia)) as W.
 assert (Y:(p4 (S (returnSize n))<=Z.of_nat a<=16*p4 (returnSize n))%Z).
 { split;[exact Low|]. rewrite Val. exact (token_cap _ _ _ Br Ok Info). }
 destruct (one_block n irr l R a src Br (proj2 Test) Lift W Y Run Date)
   as (Early & Guard & dst & Path & End).
 split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|]. split;[exact Early|].
 pose proof (debt_nonnegative (highQ n) (exitHeight n) _ (high_scale n Br)
   (proj2 (proj1 Info))) as Pos.
 exists l,R,a,g,dst.
 split;[exact Rear|]. split;[split;[exact Y|pose proof (same_dv _ _ _ _ _ _ EqG) as Same;unfold tagged in *;unfold returnReserve in Bill;unfold returnSize in Far,EqG,Bill |- *;clear - Far Bill EqG Pos Same;lia]|].
 split;[exact Guard|]. split;[|exact (conj Path End)].
 exact (block_payment n irr l R a src k Br (proj2 Test) Lift Gate W Y Date).
Qed.
Definition shortPath_tag n k tail lim chunks idx wait :=
 let ka:=level n in let irr:=branch n in let e:=returnSize n in
 let D:=highTable ka in let ds:=threeD ka 3 in
 let r:=remB ka irr 8 111 in
 chunks=2*pairsB irr 8 111 /\ idx=indexB irr 8 111 /\ wait=waitB irr 8 111 /\
 first_request ds (D 3) highMode 48 63 /\
 exists l R y b src dst,
 let out:=outputB 2 D ka irr highMode 8 48 (empty_fields y) 63 in
 mk6 *> trainE e b tail=den R 0inf /\
 (p4 (S e)<=Z.of_nat y<=16*p4 e /\ tagged lim (power e) b)%Z /\
 short_column 2 D highMode 111 r e out /\
 payable (tuned ka k) (column_input 2 D highMode 111 r) out /\
 c0 -[tm]->+ src /\ at_request n irr l R ds 8 highMode 111 out src /\
 src -[tm]->+ dst /\ short_at n irr l R ds 8 highMode 111 out dst.
Local Opaque at_request short_at column_input outputB lin3e283_scheme.rows_at lin3e41_tow.TInv payable.
Theorem pass_request_tag n k tail lim chunks idx wait :
 let ka:=level n in
 initialTests n -> lifts3 ka 3 ->
 fundedEnd_tag n k tail lim chunks idx wait -> shortPath_tag n k tail lim chunks idx wait.
Proof.
 intros ka Test L (A & B & C & First & l & R & y & b & src & Rear & Cap & Short & Pay & Run & At).
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (proj1 Short) as Fit. pose proof (proj2 (proj2 (proj2 Short))) as Last.
 pose proof (tuned_stop ka k _ _ Last Pay) as End.
 destruct (short_request 2 n (branch n) l R 3 (ka+7) (ka+8) 3 0 0 0 8 highMode 111
   _ src (sizes_ok ka 3 3 K) (high_uniform ka K (proj2 Test) L)
   (call111 _ _ _ _) Fit End (proj1 At)) as [dst [Path Stop]].
 split;[exact A|]. split;[exact B|]. split;[exact C|]. split;[exact First|].
 exists l,R,y,b,src,dst.
 exact (conj Rear (conj Cap (conj Short (conj Pay (conj Run (conj At (conj Path Stop))))))).
Qed.
