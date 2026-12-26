From L3 Require lin3e137_cnt lin3e221_loop lin3e257_measured lin3e259_block lin3e263_period lin3e264_layout lin3e268_profile lin3e27_geo lin3e281_clock lin3e283_live lin3e283_request lin3e283_scheme lin3e284_period lin3e284_shelf lin3e287_clock lin3e287_level lin3e290_sizes lin3e303_exact lin3e303_scalar lin3e304_scan lin3e38_k2 lin3e38_up lin3e39_inst lin3e41_fin lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e41_fin lin3e38_up lin3e259_block lin3e221_loop lin3e39_inst lin3e263_period lin3e264_layout lin3e281_clock lin3e283_scheme lin3e283_live lin3e283_request lin3e268_profile lin3e137_cnt lin3e257_measured lin3e284_shelf lin3e284_period lin3e287_clock lin3e287_level.
Import ListNotations.
From L3 Require Import lin3e38_k2 lin3e290_sizes lin3e27_geo lin3e303_exact lin3e303_scalar lin3e304_scan.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque vL lin3e303_number.ceiling lin3e303_bound.tower_bound scheduled rows_at lin3e227_relay.balanceAt cntA lin3e287_test.first_input sized.
Definition periods_fit ka A b m r periods :=
 scan ka A b periods 0 (S m) (vL (lamT 0) (kapT ka 0) r).
Theorem period_criterion periods n irr l Rt v x u y a j w A b m top c :
 let ka:=level n in let N:=cntA (S n) irr in let q:=cycle_length m in let Q:=16*b+q in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let ds:=shelf d f p m in let z:=delayed A b m 1 in
 let Table:=table_at ka v x u y a j w in let r:=currentR ka A Q in
 0<periods -> 2*pairsAt A Q<=N -> DatedInv n N l Rt ds A z Q top c ->
 (sized (S m) Table z Q r (periods*q) <-> periods_fit ka A b m r periods).
Proof.
 intros ka N q Q d f p ds z Table r Pos J [X T].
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
 pose proof (scan_equiv (S m) (profile d f p) z Q r st t top ka A b 0 periods) as R.
 cbv zeta in R. rewrite profile_tail in R. cbn [profile] in R.
 specialize (R D (hres2_K ka K) (proj1 T) Head X W Pos).
 exact (R (fun h=>numeric_table ka v x u y a j w h) eq_refl eq_refl).
Qed.
Theorem one_period n irr l Rt v x u y a j w A b m top c :
 let ka:=level n in let N:=cntA (S n) irr in let q:=cycle_length m in let Q:=16*b+q in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let ds:=shelf d f p m in let z:=delayed A b m 1 in let r:=currentR ka A Q in
 2*pairsAt A Q<=N -> DatedInv n N l Rt ds A z Q top c ->
 (periods_fit ka A b m r 1 <-> enough_weight ka A b m r).
Proof.
 intros ka N q Q d f p ds z r J H.
 pose proof (period_criterion 1 n irr l Rt v x u y a j w A b m top c ltac:(lia) J H) as T.
 cbv zeta in T. rewrite Nat.mul_1_l in T. etransitivity;[exact (iff_sym T)|].
 exact (level_criterion n irr l Rt v x u y a j w A b m top c J H).
Qed.
