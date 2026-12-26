From L3 Require lin3e137_cnt lin3e20_zone lin3e221_loop lin3e257_budget lin3e257_forget lin3e257_measured lin3e259_block lin3e263_period lin3e264_layout lin3e268_profile lin3e273_local lin3e277_rows lin3e281_clock lin3e283_live lin3e283_request lin3e283_scheme lin3e284_period lin3e284_shelf lin3e287_clock lin3e287_level lin3e288_level lin3e292_room lin3e294_result lin3e298_range lin3e298_table lin3e38_k2 lin3e38_up lin3e41_fin lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e41_fin lin3e38_up lin3e257_budget lin3e257_forget lin3e273_local lin3e259_block lin3e221_loop lin3e38_k2 lin3e263_period lin3e264_layout lin3e281_clock lin3e283_scheme lin3e283_live lin3e283_request lin3e268_profile lin3e137_cnt lin3e257_measured lin3e284_shelf lin3e284_period lin3e20_zone lin3e287_clock lin3e287_level lin3e292_room lin3e288_level lin3e277_rows lin3e294_result lin3e298_range lin3e298_table.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition exception ka v x u y a j w A b m top span :=
 let D:=table_at ka v x u y a j w in let Q:=16*b+cycle_length m in
 let r:=terminal_input (S m) D (delayed A b m 1) Q (currentR ka A Q) in
 ~level_checks ka v x u y a j w A b m top /\
 outside (D (S m)) (D (S (S m))) r top span.
Local Opaque higher lin3e288_table.checks_at lin3e284_flow.fields lin3e227_relay.balanceAt lin3e284_flow.charges lin3e285_index.history lin3e285_index.payable_at TowD lin3e34_tr.First lin3e258_scale.fixedClass lin3e287_feed.affine_feed on_time TInv betweenD rows_at scheduled cntA.
Theorem next_exception n irr l Rt v x u y a j w A b m z r span c :
 let ka:=level n in let N:=cntA (S n) irr in let q:=cycle_length m in let Q:=16*b+q in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let ds:=shelf d f p m in let mode:=delayed A b m 1 in
 let table:=table_at ka v x u y a j w in let last:=table (S m) in
 let gap:=(snd (lin3e294_result.finish last r z span)-2)%N in
 let top:lin3e257_budget.fields:=(markers z,gap,None,None) in
 lin3e273_local.payable last r z -> lin3e277_rows.last_test last r z ->
 separation (S (Pnx (dP last))) span ->
 2*pairsAt A Q<=N -> DatedInv n N l Rt ds A mode Q top c ->
 exception ka v x u y a j w A b m top span.
Proof.
 intros ka N q Q d f p ds mode table last gap top Pay Test Sep J [X T].
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (upper_regular ka v x u y a j w m K) as [R [_ W]].
 destruct (upper_regular ka v x u y a j w (S m) K) as [F [U _]].
 pose proof (finish_gap last r z span R W Pay Test Sep) as B.
 assert (L:dP (table (S (S m)))=Pnx (dP last)).
 { unfold last,table. rewrite (proj1 (upper_scale ka v x u y a j w (S m))),
     (proj1 (upper_scale ka v x u y a j w m)). reflexivity. }
 assert (Y:(0<=dM (table (S (S m))))%Z) by (unfold table;lia).
 assert (E:Q=due m b 0+1).
 { unfold Q,q,due,request_time,firstTime. unfold cycle_length.
   pose proof (Nat.pow_nonzero 4 (S (S m)) ltac:(lia)). lia. }
 assert (M:m<=extraCount b Q) by (rewrite E;pose proof (due_capacity m b 0);lia).
 pose proof (shelf_ok n irr Q A b a j w v x u y m M J) as D.
 fold ka in T,X. set (ss:=rows_at ds mode Q (currentR ka A Q) top) in *.
 destruct ss as [|s t];[exact (False_rect _ (proj1 (proj2 T)))|].
 pose proof (period_obstruction (S m) (profile d f p) mode Q (currentR ka A Q) s t (markers z) gap span) as G.
 cbv zeta in G. rewrite profile_tail in G. cbn [profile] in G.
 specialize (G D). specialize (G (hres2_K ka ltac:(unfold ka,level;lia)) (proj1 T)).
 assert (Head:Firstd d (currentR ka A Q) (rsOf s)) by exact (proj2 (proj1 (proj2 T))).
 specialize (G Head X). specialize (G (cycle_dates A b m) R L F Y Sep B).
 exact G.
Qed.
