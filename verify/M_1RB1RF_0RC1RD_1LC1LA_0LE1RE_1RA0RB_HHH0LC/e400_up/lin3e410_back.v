From L3 Require Import lin3e216_room lin3e233_train.
From Coq Require List. Import Coq.Lists.List.ListNotations.
From L3 Require Import lin3e41_tow lin3e38_lvl.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_relay lin3e279_rows lin3e228_free lin3e38_k2 lin3e221_loop lin3e282_funded lin3e366_train lin3e409_rows lin3e369_relay lin3e228_loop lin3e257_peak lin3e283_scheme lin3e287_test lin3e390_depth lin3e283_test lin3e288_table lin3e391_column lin3e280_gap lin3e281_clear lin3e282_row lin3e410_links lin3e293_reserve lin3e374_dates lin3e390_span lin3e287_level.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma deposit d ds e p v R ka :
 3<=ka -> dP d=PL ka 1 -> TowD (d::ds) -> installed_train (d::ds) e p v R ->
 top_reserve (d::ds) (N.of_nat v).
Proof.
 intros K D T (_ & _ & B).
 refine (direct_top _ _ _ _ p _ K D T _).
 pose proof (compare_p4 (p+child_size (d::ds)) (S (height (d::ds) e p))
   ltac:(unfold height,sizeD,z3;lia)) as H. lia.
Qed.
Local Opaque cleared rebuild installed_train TInv scheduled column_input column_fits balanceAt.
Theorem reset_at h n irr l Rt v x u y a j w A z Q top src R e p b dst :
 let ka:=level n in let D:=table_at ka v x u y a j w in let ds:=descriptors h D in
 let r:=remB ka irr A Q in let ss:=rows_at ds z Q r top in
 2<=A -> TowD ds -> uniform h D -> appendRow ds (D (S h)) z Q<>[] ->
 column_fits h D z Q r -> (sizeTest (D h) (column_input h D z Q r,top)<=dM (D h))%Z ->
 window ka (indexB irr A Q) (waitB irr A Q) 2 ->
 DatedBoth n irr l Rt ds A z Q top src ->
 installed_train ds e p b R ->
 RelayAt n irr (pairsB irr A (Q+1)) (indexB irr A (Q+1)) (waitB irr A (Q+1)) l
    (den (rebuild ds ss r (N.of_nat b) R) 0inf) dst ->
 DatedBoth n irr l R ds A z (Q+1) (empty_top top (N.of_nat b)) dst.
Proof.
 intros ka D ds r ss HA T U Full Fit Pay W [X [H [F G]]] Price Relay.
 assert (K:3<=ka) by (unfold ka,level;lia).
 fold ka r ss in X,H,F,G.
 destruct ss as [|s t];[contradiction|].
 pose proof (deposit (D 0) (row_tail h D) e p b R ka K eq_refl T Price) as Cap.
 destruct (cleared_links h D z Q r top s t _ _ T (hres2_K ka K) H (proj2 F)
    X U Full Fit Pay Cap) as (Valid & Head).
 pose proof (cleared_schedule _ _ _ _ _ r (N.of_nat b) _ X Full) as Date.
 refine (enter_both n irr l R (ka+5) (ka+6) v (row_tail h D)
    (cleared ds (s::t) r (N.of_nat b)) A z (Q+1) _ dst T Date _).
 split;[exact Valid|]. split.
 - destruct (advance_indices irr A Q 1 HA) as [I J]. rewrite I,J.
   set (i:=indexB irr A Q) in *. set (k:=waitB irr A Q) in *.
   replace (i+8*1) with (nextEight i) by (unfold nextEight;lia).
   replace (k+2*1) with (twoExtra k) by (unfold twoExtra;lia).
   pose proof (window_checks _ _ _ _ K W 1 ltac:(lia)) as M.
   replace (i+8*1) with (nextEight i) in M by (unfold nextEight;lia).
   replace (k+2*1) with (twoExtra k) in M by (unfold twoExtra;lia).
   fold ds in Valid,Head.
   destruct (cleared ds (s::t) r (N.of_nat b)) as [|row rows];[contradiction|].
   exact (align_next ka i k row K (proj1 (proj2 (proj2 (proj2 G)))) M (proj1 Valid) Head).
 - rewrite <-installed, (installed_zone _ _ _ _ T) in Relay. exact Relay.
Qed.
