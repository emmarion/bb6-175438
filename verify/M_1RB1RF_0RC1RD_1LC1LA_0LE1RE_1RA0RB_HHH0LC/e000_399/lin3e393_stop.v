From BusyCoq Require TM.
From L3 Require lin3e137_cnt lin3e221_loop lin3e277_relay lin3e283_scheme lin3e283_test lin3e287_level lin3e287_test lin3e288_table lin3e368_origin lin3e374_dates lin3e38_k2 lin3e390_depth lin3e391_column lin3e393_column lin3e393_relay lin3e41_tow lin3r_rules.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e38_k2.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e221_loop.
Import ListNotations.
From L3 Require Import lin3e283_scheme lin3e287_test lin3e390_depth lin3e137_cnt lin3e368_origin lin3e374_dates lin3e277_relay lin3e283_test lin3e287_level lin3e288_table lin3e391_column lin3e393_column lin3e393_relay.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition short_at n irr l Rt ds A z Q top dst :=
 let ka:=level n in let r:=remB ka irr A Q in
 let left:=restAt ka irr (cntA (S n) irr) (pairsB irr A Q) l in
 tower_stop ka 0 0 (indexB irr A Q) (waitB irr A Q) left Rt ds (rows_at ds z Q r top) dst.
Local Opaque scheduled TInv lin3e227_relay.balanceAt tower_stop rows_at end_run column_input column_fits.
Theorem short_request h n irr l Rt v x u y a b w A z Q top src :
 let ka:=level n in let D:=table_at ka v x u y a b w in let ds:=descriptors h D in
 let r:=remB ka irr A Q in
 TowD ds -> uniform h D -> appendRow ds (D (S h)) z Q<>[] ->
 column_fits h D z Q r -> end_run (D h) (column_input h D z Q r) top ->
 DatedBoth n irr l Rt ds A z Q top src ->
 exists dst,src -[tm]->+ dst /\ short_at n irr l Rt ds A z Q top dst.
Proof.
 intros ka D ds r T U Full Fit End [X [I0 [B R]]].
 assert (K:3<=ka) by (unfold ka,level;lia).
 unfold short_at. fold ka r. fold ka r in X,I0,B,R.
 destruct (rows_at ds z Q r top) as [|s t];[contradiction|].
 pose proof (stop_column h D z Q r top s t (D (S h)) T (hres2_K ka K)
   I0 (proj2 B) X U Full Fit End) as Run.
 exact (relay_stop_at n irr (pairsB irr A Q) (indexB irr A Q) (waitB irr A Q)
   l Rt (D 0) (row_tail h D) s t src eq_refl Run R).
Qed.
