From L3 Require lin3e137_cnt lin3e221_loop lin3e228_loop lin3e257_budget lin3e257_counts lin3e257_measured lin3e258_forecast lin3e259_block lin3e259_index lin3e259_linked lin3e259_shape lin3e263_age lin3e264_layout lin3e268_profile lin3e283_age lin3e283_live lin3e283_request lin3e283_scheme lin3e284_shelf lin3e287_level lin3e287_test lin3e288_table lin3e289_level lin3e289_lower lin3e290_capacity lin3e290_middle lin3e290_peak lin3e290_sizes lin3e290_tail lin3e38_k2 lin3e38_up lin3e41_fin lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e41_fin lin3e38_up lin3e257_budget lin3e258_forecast lin3e259_index.
Import ListNotations.
From L3 Require Import lin3e263_age lin3e259_linked lin3e259_shape lin3e257_counts lin3e259_block lin3e221_loop lin3e228_loop lin3e38_k2 lin3e264_layout lin3e283_age lin3e283_scheme lin3e283_live lin3e283_request lin3e268_profile lin3e137_cnt lin3e257_measured lin3e284_shelf lin3e287_test lin3e287_level lin3e288_table lin3e289_lower lin3e289_level lin3e290_peak lin3e290_sizes lin3e290_capacity lin3e290_middle lin3e290_tail.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e259_origin.recover lin3e259_origin.incoming higher cost_at result_at lin3e284_flow.fields lin3e227_relay.balanceAt lin3e284_flow.charges lin3e285_index.history lin3e285_index.payable_at TowD lin3e34_tr.First lin3e258_scale.fixedClass lin3e287_feed.affine_feed TInv betweenD rows_at scheduled cntA.
Theorem cost_tail n irr l Rt v x u y a j w A b m s Q top c look q :
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let ds:=shelf d f p m in let z:=delayed A b m s in
 2<=A -> m<=extraCount b Q ->
 lin3e289_lower.synced (S m) z Q q -> uniform (S m) (table_at ka v x u y a j w) ->
 2<=look -> headroom A Q q look -> window ka (indexAt A Q) (waitingAt A Q) (q-1+look) ->
 2*pairsAt A Q<=N -> DatedInv n N l Rt ds A z Q top c ->
 (cost ka v x u y a j w A b m s Q top q <->
   remaining m (table_at ka v x u y a j w) z Q (currentR ka A Q) q).
Proof.
 intros ka N d f p ds z B M W G0 L O V J [X T].
 pose proof (shelf_ok n irr Q A b a j w v x u y m M J) as D.
 cbv zeta in D. fold ka d f p in D.
 assert (K:3<=ka) by (unfold ka,level;lia).
 fold ka in T,X. set (ss:=rows_at ds z Q (currentR ka A Q) top) in *.
 destruct ss as [|st t];[exact (False_rect _ (proj1 (proj2 T)))|].
 assert (Head:Firstd d (currentR ka A Q) (rsOf st)) by exact (proj2 (proj1 (proj2 T))).
 pose proof (sizes_exact (S m) (profile d f p) z Q (currentR ka A Q) top st t q) as G.
 cbv zeta in G. rewrite profile_tail in G. cbn [profile] in G.
 specialize (G D (hres2_K ka K) (proj1 T) Head X W G0).
 eapply iff_trans;[exact G|]. apply drop_two.
 - exact (bottom_bound ka v A Q b q look K B L (proj1 O) V).
 - destruct t as [|hi t];[destruct X as [_ X];contradiction|].
   destruct (link_exists _ _ _ _ _ _ (proj1 (proj2 D)) (proj1 T)) as [r Init].
   pose proof (linked_summary _ _ _ _ _ (proj1 D) (hres2_K ka K) (proj1 Init) Head) as E.
   pose proof (proj1 X) as Date. destruct (proj2 Date) as [C Len].
   rewrite marker_brief in Len. rewrite brief_phase in C.
   assert (Z0:clockAt Q=0) by exact (proj1 (proj1 W)).
   cbv zeta in E. rewrite C,Len,Z0 in E.
   change (start_fields d z Q (currentR ka A Q)=brief st /\ first_input d z Q (currentR ka A Q)=r) in E.
   change (fits_at f (source (over z)) (age z Q) (first_input d z Q (currentR ka A Q)) (q/4)). rewrite (proj2 E).
   assert (Time:age z Q=Q/4).
   { unfold z,delayed. rewrite age_lower. unfold upperTime. cbn [omitted]. apply Nat.sub_0_r. }
   rewrite Time. exact (middle_bound ka v x u y A Q b q look st r K (proj1 (proj1 T)) Head
      (proj1 Init) Date Z0 V O).
Qed.
