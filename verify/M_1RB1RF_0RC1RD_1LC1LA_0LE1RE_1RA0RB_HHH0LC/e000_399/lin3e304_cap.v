From L3 Require lin3e137_cnt lin3e221_loop lin3e238_formula lin3e257_measured lin3e259_block lin3e268_profile lin3e27_geo lin3e283_live lin3e283_request lin3e283_scheme lin3e284_period lin3e284_shelf lin3e287_level lin3e290_sizes lin3e303_scalar lin3e304_criterion lin3e304_cut lin3e38_fin lin3e38_k2 lin3e38_up lin3e39_inst lin3e41_fin lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e41_fin lin3e38_up lin3e259_block lin3e221_loop lin3e39_inst lin3e283_scheme lin3e283_live lin3e283_request lin3e268_profile lin3e137_cnt lin3e257_measured lin3e284_shelf lin3e284_period lin3e287_level.
Import ListNotations.
From L3 Require Import lin3e38_k2 lin3e290_sizes lin3e27_geo lin3e38_fin lin3e303_scalar lin3e304_criterion lin3e304_cut lin3e238_formula.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e227_relay.balanceAt kap2K cntA rows_at.
Lemma returned_positive ka A Q v rs :
 3<=ka -> Firstd (lowD ka v) (currentR ka A Q) rs ->
 (0<vL (lamT 0) (kapT ka 0) (currentR ka A Q))%Z.
Proof.
 intros K H. assert (L:(lo2K ka<=currentR ka A Q)%Z) by exact (proj1 (proj2 H)).
 change (0<vL lam2 (kap2K ka) (currentR ka A Q))%Z.
 pose proof (kap_positive ka K). unfold lo2K in L. unfold vL,lam2. lia.
Qed.
Local Opaque vL sized enough_weight.
Theorem capacity_cutoff n irr l Rt v x u y a j w A b m top c :
 let ka:=level n in let N:=cntA (S n) irr in let q:=cycle_length m in let Q:=16*b+q in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let ds:=shelf d f p m in let z:=delayed A b m 1 in
 let Table:=table_at ka v x u y a j w in let r:=currentR ka A Q in
 2*pairsAt A Q<=N -> DatedInv n N l Rt ds A z Q top c ->
 exists h, (enough_weight ka A b m r <-> 0<h) /\
   forall periods, 0<periods ->
     (periods_fit ka A b m r periods <-> periods<=h) /\
     (sized (S m) Table z Q r (periods*q) <-> periods<=h).
Proof.
 intros ka N q Q d f p ds z Table r J H.
 assert (Pos:(0<vL (lamT 0) (kapT ka 0) r)%Z).
 { destruct H as [X T]. fold ka in T,X.
   set (ss:=rows_at ds z Q (currentR ka A Q) top) in *.
   destruct ss as [|st t];[exact (False_rect _ (proj1 (proj2 T)))|].
   apply (returned_positive ka A Q v (rsOf st) ltac:(unfold ka,level;lia)).
   exact (proj2 (proj1 (proj2 T))). }
 destruct (scan_cutoff ka A b 0 (S m) _ Pos) as [h Cut].
 exists h. split.
 - etransitivity;[exact (iff_sym (one_period n irr l Rt v x u y a j w A b m top c J H))|].
   exact (Cut 1 ltac:(lia)).
 - intros periods P. split;[exact (Cut periods P)|].
   etransitivity;[exact (period_criterion periods n irr l Rt v x u y a j w A b m top c P J H)|].
   exact (Cut periods P).
Qed.
