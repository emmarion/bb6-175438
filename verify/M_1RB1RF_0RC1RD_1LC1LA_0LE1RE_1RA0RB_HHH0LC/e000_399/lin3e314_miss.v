From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_fin lin3e257_gate lin3e259_block lin3e221_loop lin3e255_run lin3e283_scheme lin3e283_test lin3e283_live lin3e283_request lin3e268_profile lin3e137_cnt lin3e257_measured lin3e284_shelf lin3e284_period lin3e287_test lin3e287_level lin3e288_table.
Import ListNotations.
From L3 Require Import lin3e284_flow lin3e309_link lin3e310_payment lin3e307_dates lin3e312_root lin3e312_block lin3e310_span lin3e289_level lin3e312_dates lin3e312_charge lin3e309_cost lin3e313_peel lin3e313_column lin3e313_travel lin3e314_here lin3e314_clock lin3e314_dated lin3e314_root.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque DatedInv canPay located output block_prices fields cntA reject_height.
Lemma due_root ka v A b m s Q :
 due_here (lowD ka v) (delayed A b m s) Q (currentR ka A Q) -> root_fits ka A Q.
Proof. unfold due_here,outR,root_fits. exact (fun H=>H). Qed.
Theorem arithmetic_miss n irr l Rt v x u y a j w A b m k top c q :
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let ds:=shelf d f p m in let z:=delayed A b m (S k) in
 let Q:=cycle_at b m (S k) in let D:=table_at ka v x u y a j w in
 5<=ka -> 2<=A -> S q<cycle_length m -> uniform (S m) D ->
 block_prices ka A b m Q q -> ~block_prices ka A b m Q (S q) ->
 DatedInv n N l Rt ds A z Q top c ->
 let out:=output ka v x u y a j w A b m (S k) Q top q in
 let r:=currentR ka A (Q+q) in let ss:=rows_at ds z (Q+q) r out in
 let h:=reject_height (S m) D z (Q+q) r in
 h<=S m /\ exists mid, trip q c mid /\ DatedInv n N l Rt ds A z (Q+q) out mid /\
 located (target h D z (Q+q) r) h ds ss Rt mid.
Proof.
 intros ka N d f p ds z Q D K B U G Good Bad T out r ss h.
 assert (Lo:q<cycle_length m) by lia.
 destruct (paid_prefix n irr l Rt v x u y a j w A b m k top c q K B Lo G Good T)
   as (mid & Path & End).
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
   assert (Eq:fields q ka ds (p m) A z Q top=out) by exact (O Good).
   rewrite Eq in Miss. exact (Miss P). }
 assert (S0:D 0::row_tail (S m) D=ds).
 { unfold D,table_at. rewrite profile_tail. reflexivity. }
 pose proof (dated_location (S m) D (p m) n N l Rt A z (Q+q) out mid) as Y.
 cbv zeta in Y. rewrite S0 in Y.
 destruct (Y (ex_intro _ v eq_refl) L G
   (before_end _ _ _ _ (aligned_cycle A b m (S k) (S q) U)) No End) as [J C].
 split;[exact J|]. exists mid. exact (conj Path (conj End C)).
Qed.
