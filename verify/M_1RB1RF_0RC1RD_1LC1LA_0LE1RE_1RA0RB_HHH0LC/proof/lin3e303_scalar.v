From L3 Require Import e227_to_e335_child e232_to_e493_land e235_to_e538_residue e239_to_e506_start e252_to_e391_range e267_to_e581_range
 e27_to_e38_up e30_to_e40_chk e38_to_e579_speed e39_to_w08_pow e74_to_e196_spill.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require lin3e41_tow lin3e221_loop lin3e27_geo.
Import lin3e41_tow lin3e41_fin lin3e38_up lin3e259_block lin3e221_loop lin3e39_inst lin3e263_period lin3e264_layout lin3e281_clock lin3e283_scheme
 lin3e283_live lin3e283_request lin3e268_profile lin3e137_cnt lin3e257_measured lin3e284_shelf lin3e284_period lin3e287_clock lin3e287_level
 lin3e38_k2 lin3e290_sizes lin3e27_geo lin3e303_bound lin3e303_number lin3e303_exact.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition enough_weight ka A b m r :=
 (vL (lamT 0) (kapT ka 0) r<=ceiling ka A b 0 (S m))%Z.
Local Opaque vL ceiling tower_bound scheduled rows_at lin3e227_relay.balanceAt cntA lin3e287_test.first_input sized.
Theorem level_criterion n irr l Rt v x u y a j w A b m top c :
 let ka:=level n in let N:=cntA (S n) irr in let q:=cycle_length m in let Q:=16*b+q in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let ds:=shelf d f p m in let z:=delayed A b m 1 in
 let Table:=table_at ka v x u y a j w in let r:=currentR ka A Q in
 2*pairsAt A Q<=N -> DatedInv n N l Rt ds A z Q top c ->
 (sized (S m) Table z Q r q <-> enough_weight ka A b m r).
Proof.
 intros ka N q Q d f p ds z Table r J [X T].
 assert (E:Q=due m b 0+1).
 { unfold Q,q,due,request_time,firstTime. unfold cycle_length.
   pose proof (Nat.pow_nonzero 4 (S (S m)) ltac:(lia)). lia. }
 assert (M:m<=extraCount b Q) by (rewrite E;pose proof (due_capacity m b 0);lia).
 pose proof (shelf_ok n irr Q A b a j w v x u y m M J) as D.
 cbv zeta in D. fold ka d f p in D.
 assert (K:3<=ka) by (unfold ka,level;lia).
 fold ka in T,X. set (ss:=rows_at ds z Q (currentR ka A Q) top) in *.
 destruct ss as [|st t];[exact (False_rect _ (proj1 (proj2 T)))|].
 assert (Head:Firstd d (currentR ka A Q) (rsOf st)) by exact (proj2 (proj1 (proj2 T))).
 pose proof (cycle_dates A b m) as W.
 pose proof (single_bound (S m) (profile d f p) z Q r st t top) as R.
 cbv zeta in R. rewrite profile_tail in R. cbn [profile] in R.
 specialize (R D (hres2_K ka K) (proj1 T) Head X W).
 assert (Eq:tower_bound (S m) (profile d f p) z Q=ceiling ka A b 0 (S m)).
 { exact (numeric_bound (S m) ka A b 0 Table (fun i=>numeric_table ka v x u y a j w i)). }
 rewrite Eq in R. exact R.
Qed.
Local Transparent sized.
