From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e41_fin lin3e38_up.
Import ListNotations.
From L3 Require Import lin3e259_block lin3e221_loop lin3e38_k2 lin3e264_layout lin3e283_scheme lin3e283_live lin3e283_request lin3e268_profile lin3e137_cnt lin3e257_measured lin3e284_shelf lin3e287_level lin3e288_table lin3e289_lower lin3e289_level lin3e290_sizes lin3e224_class lin3e310_entry lin3e38_fin.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem size_bill n irr l Rt v x u y a j w A b m s Q top c q :
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let ds:=shelf d f p m in let z:=delayed A b m s in
 2<=A -> m<=extraCount b Q ->
 lin3e289_lower.synced (S m) z Q q -> uniform (S m) (table_at ka v x u y a j w) ->
 2*pairsAt A Q<=N -> DatedInv n N l Rt ds A z Q top c ->
 (cost ka v x u y a j w A b m s Q top q <->
   sized (S m) (table_at ka v x u y a j w) z Q (currentR ka A Q) q).
Proof.
 intros ka N d f p ds z B M W G0 J [X T].
 pose proof (shelf_ok n irr Q A b a j w v x u y m M J) as D.
 cbv zeta in D. fold ka d f p in D.
 assert (K:3<=ka) by (unfold ka,level;lia).
 fold ka in T,X. set (ss:=rows_at ds z Q (currentR ka A Q) top) in *.
 destruct ss as [|st t];[exact (False_rect _ (proj1 (proj2 T)))|].
 assert (Head:Firstd d (currentR ka A Q) (rsOf st)) by exact (proj2 (proj1 (proj2 T))).
 pose proof (sizes_exact (S m) (profile d f p) z Q (currentR ka A Q) top st t q) as G.
 cbv zeta in G. rewrite profile_tail in G. cbn [profile] in G.
 specialize (G D (hres2_K ka K) (proj1 T) Head X W G0).
 exact G.
Qed.
Lemma dated_start n N l Rt ds A z Q top c :
 DatedInv n N l Rt ds A z Q top c ->
 largeExp (level n) (indexAt A Q) (waitingAt A Q) /\ (0<=currentR (level n) A Q)%Z.
Proof.
 intros [_ [_ [H R]]].
 split.
 - apply exp_from_gates. exact (proj1 (proj2 (proj2 (proj2 R)))).
 - destruct (rows_at ds z Q (currentR (level n) A Q) top) as [|st t];[contradiction|].
   apply Z.le_trans with (lo2K (level n)).
   + unfold lo2K. apply N2Z.is_nonneg.
   + exact (proj1 (proj2 (proj2 H))).
Qed.
