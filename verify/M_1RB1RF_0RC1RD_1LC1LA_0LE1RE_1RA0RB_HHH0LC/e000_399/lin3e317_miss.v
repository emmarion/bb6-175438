From L3 Require lin3e137_cnt lin3e221_loop lin3e255_run lin3e257_measured lin3e258_scale lin3e259_block lin3e268_profile lin3e283_live lin3e283_request lin3e283_scheme lin3e283_test lin3e284_flow lin3e284_period lin3e284_shelf lin3e287_level lin3e287_test lin3e288_table lin3e289_level lin3e307_dates lin3e309_link lin3e310_payment lin3e310_span lin3e312_block lin3e312_charge lin3e312_dates lin3e312_root lin3e314_clock lin3e314_miss lin3e314_root lin3e317_dated lin3e317_sent lin3e38_k2 lin3e38_up lin3e41_fin lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e41_fin lin3e38_up.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e259_block lin3e283_scheme lin3e283_live lin3e257_measured lin3e258_scale lin3e314_clock lin3e287_test lin3e288_table lin3e283_test lin3e317_sent lin3e38_k2 lin3e310_payment lin3e310_span lin3e283_request lin3e137_cnt lin3e317_dated lin3e314_miss lin3e314_root lin3e312_block lin3e312_charge lin3e312_dates lin3e312_root lin3e307_dates lin3e289_level lin3e284_shelf lin3e268_profile lin3e287_level lin3e309_link lin3e255_run lin3e284_period lin3e284_flow.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e227_relay.balanceAt output block_prices reject_height canPay.
Lemma dated_sends k D v e n N l Rt A z Q top c :
 let ka:=level n in let r:=currentR ka A Q in let rows:=D 0::row_tail k D in
 D 0=lowD ka v -> TowD rows -> uniform k D ->
 internal k z Q -> ~canPay rows e z Q r top ->
 DatedInv n N l Rt rows A z Q top c ->
 sent (reject_height k D z Q r) D z Q r.
Proof.
 intros ka r rows V L G U N0 [X T].
 fold ka r in X,T. destruct (rows_at rows z Q r top) as [|st t];[exact (False_rect _ (proj1 (proj2 T)))|].
 assert (K:fixedClass (D 0)) by (rewrite V;exact (hres2_K ka ltac:(unfold ka,level;lia))).
 assert (R:Firstd (D 0) r (rsOf st)) by (rewrite V;exact (proj2 (proj1 (proj2 T)))).
 exact (sends k D e st t z Q r top L K (proj1 T) R X G U N0).
Qed.
Theorem return_at_miss n irr l Rt v x u y a j w A b m k top c q mid h cut :
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let ds:=shelf d f p m in let z:=delayed A b m (S k) in
 let Q:=cycle_at b m (S k) in let D:=table_at ka v x u y a j w in
 5<=ka -> 2<=A -> S q<cycle_length m -> uniform (S m) D ->
 block_prices ka A b m Q q -> ~block_prices ka A b m Q (S q) ->
 DatedInv n N l Rt ds A z Q top c ->
 let out:=output ka v x u y a j w A b m (S k) Q top q in
 let r:=currentR ka A (Q+q) in
 DatedInv n N l Rt ds A z (Q+q) out mid ->
 reject_height (S m) D z (Q+q) r=S h -> S h<=S m ->
 guard_at (S h) D z (Q+q) r cut ->
 returned n N l Rt (S m) D A z (Q+q) out mid h cut.
Proof.
 intros ka N d f p ds z Q D K B U G Good Bad T out r End Eq Bound Guard.
 assert (Lo:q<cycle_length m) by lia.
 pose proof (dated_budget _ _ _ _ _ _ _ _ _ _ T) as Budget.
 pose proof (entry_count b m k) as M.
 pose proof (shelf_ok n irr Q A b a j w v x u y m M Budget) as L.
 assert (No:~canPay ds (p m) z (Q+q) r out).
 { intro P. destruct (G 0 (Nat.lt_0_succ _)) as [W F].
   pose proof (root_payment n N l Rt v f (map p (seq 0 m)) (p m) A z (Q+q) out mid L W F End P) as R.
   destruct (dated_start _ _ _ _ _ _ _ _ _ _ T) as [E H].
   pose proof (proj2 (root_date ka A Q q v 1 b ltac:(clear -K;lia) B E) (due_root ka v A b m (S k) (Q+q) R)) as Fit.
   pose proof (proj1 (root_block n irr A Q (S q) v 1 b B E H (Nat.lt_0_succ _)
     (or_intror K) Fit)) as Win.
   pose proof (window_shrink _ _ _ _ (q-1+2) Win ltac:(lia) ltac:(lia)) as W0.
   destruct (cycle_payments n irr l Rt v x u y a j w A b m k top c q B Lo G W0 T) as [I O].
   destruct (cycle_payments n irr l Rt v x u y a j w A b m k top c (S q) B U G Win T) as [J _].
   pose proof (last_charge q ka ds (p m) A z Q top (proj2 I Good)
     (fun C=>Bad (proj1 J C))) as Miss.
   assert (Fld:fields q ka ds (p m) A z Q top=out) by exact (O Good).
   rewrite Fld in Miss. exact (Miss P). }
 assert (S0:D 0::row_tail (S m) D=ds).
 { unfold D,table_at. rewrite profile_tail. reflexivity. }
 change (TowD ds) in L. rewrite <-S0 in End,No,L.
 refine (dated_place n irr l Rt (S m) D v A b m (S k) (Q+q) out mid h cut
    K B eq_refl Bound L G _ Guard End).
 rewrite <-Eq.
 exact (dated_sends (S m) D v (p m) n N l Rt A z (Q+q) out mid eq_refl L G
    (before_end _ _ _ _ (aligned_cycle A b m (S k) (S q) U)) No End).
Qed.
