From L3 Require lin3e137_cnt lin3e221_loop lin3e257_measured lin3e259_block lin3e264_layout lin3e268_profile lin3e283_live lin3e283_request lin3e283_scheme lin3e284_shelf lin3e287_level lin3e289_lower lin3e290_sizes lin3e303_exact lin3e312_equiv lin3e312_root lin3e38_k2 lin3e38_up lin3e41_fin lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e41_fin lin3e38_up lin3e259_block lin3e221_loop lin3e264_layout lin3e283_scheme lin3e283_live lin3e283_request lin3e268_profile lin3e137_cnt lin3e257_measured lin3e284_shelf lin3e287_level.
Import ListNotations.
From L3 Require Import lin3e38_k2 lin3e290_sizes lin3e289_lower lin3e303_exact lin3e312_equiv lin3e312_root.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma dated_budget n N l Rt ds A z Q top c :
 DatedInv n N l Rt ds A z Q top c -> 2*pairsAt A Q<=N.
Proof. intros [_ [_ [_ R]]]. exact (proj1 (proj2 R)). Qed.
Lemma sync_zero k z Q q : lin3e289_lower.synced k z Q q -> zero_dates k z Q.
Proof.
 revert z Q q. induction k;intros z Q q H;[exact I|].
 split;[exact (proj1 (proj1 H))|exact (IHk _ _ _ (proj2 H))].
Qed.
Local Opaque lin3e27_geo.vL lin3e287_test.first_input rows_at lin3e227_relay.balanceAt cntA sized lin3e312_test.prices_fit.
Theorem block_criterion n irr l Rt v x u y a j w A b m s Q top c q :
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let ds:=shelf d f p m in let z:=delayed A b m s in
 m<=extraCount b Q -> zero_dates (S m) z Q ->
 DatedInv n N l Rt ds A z Q top c ->
 (sized (S m) (table_at ka v x u y a j w) z Q (currentR ka A Q) q <->
  block_prices ka A b m Q q).
Proof.
 intros ka N d f p ds z M W T0.
 pose proof (dated_budget _ _ _ _ _ _ _ _ _ _ T0) as J. destruct T0 as [X T].
 pose proof (shelf_ok n irr Q A b a j w v x u y m M J) as D.
 cbv zeta in D. fold ka d f p in D.
 assert (K:3<=ka) by (unfold ka,level;lia).
 fold ka in T,X. set (ss:=rows_at ds z Q (currentR ka A Q) top) in *.
 destruct ss as [|st t];[exact (False_rect _ (proj1 (proj2 T)))|].
 assert (Head:Firstd d (currentR ka A Q) (rsOf st)) by exact (proj2 (proj1 (proj2 T))).
 pose proof (prices_equiv (S m) (profile d f p) z Q (currentR ka A Q) st t top ka 0 q) as G.
 cbv zeta in G. rewrite profile_tail in G. cbn [profile] in G.
 specialize (G D (hres2_K ka K) (proj1 T) Head X W).
 exact (G (fun h=>numeric_table ka v x u y a j w h) eq_refl).
Qed.
