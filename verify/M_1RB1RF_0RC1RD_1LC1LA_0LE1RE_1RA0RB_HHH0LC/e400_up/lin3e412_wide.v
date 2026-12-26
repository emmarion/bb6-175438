From L3 Require lin3e20_zone lin3e221_loop lin3e228_loop lin3e229_window lin3e245_window lin3e251_deposit lin3e257_jump lin3e257_measured lin3e262_seed lin3e267_law lin3e272_lift lin3e273_local lin3e277_rows lin3e288_profile lin3e374_dates lin3e388_link lin3e389_date lin3e390_depth lin3e390_guard lin3e391_column lin3e391_range lin3e391_top lin3e392_lift lin3e392_tune lin3e40_w4 lin3e411_clock lin3e412_budget lin3e412_paid lin3e412_range lin3e41_fin lin3e42_fast lin3e93_sweep.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e40_w4 lin3e42_fast lin3e221_loop lin3e251_deposit lin3e262_seed.
Import ListNotations.
From L3 Require Import lin3e257_jump lin3e390_depth lin3e245_window lin3e388_link lin3e389_date lin3e390_guard lin3e391_range lin3e267_law lin3e272_lift lin3e228_loop lin3e374_dates lin3e273_local lin3e392_tune lin3e41_fin lin3e257_measured lin3e229_window lin3e411_clock lin3e412_range lin3e412_paid lin3e412_budget lin3e392_lift lin3e391_top lin3e288_profile lin3e20_zone lin3e277_rows lin3e391_column lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma marked_payment ka w e m i y :
 let z:=jumpR (highD ka) m (cleared i y) 3 in
 3<=ka -> frozenLifts (contactWidth ka) (ka+9) w (target ka 1) ->
 2*front4 ka+7<=e -> (p4 (S e)<=Z.of_nat y)%Z ->
 top_budget (highD ka) m (cleared i y) 4 ->
 payable (tuned ka w) (fst z) (snd z).
Proof.
 intros z K L B Y H. unfold z. rewrite (tune_jump ka w).
 exact (paid_marked (tuned ka w) e m i y (lvg4_K ka K) (hres4_T ka K)
   (standard_regular ka 3 3 w 2 K) (fourth_gates ka w K L) B Y (tune_four ka w _ _ H)).
Qed.
Definition wide_request ka w D Q r e v :=
 let x:=column_input 2 D highMode Q r in
 column_fits 2 D highMode Q r /\ payable (tuned ka w) x v /\
 (p4 (S e)<=2*gap_at (front4 ka) v)%Z /\ ~last_test (highD ka) x v.
Local Opaque jumpR top_input outputB column_input lin3e257_peak.sizeTest column_fits payable.
Lemma marked_tests ka w e m i y :
 let z:=jumpR (highD ka) m (cleared i y) 3 in
 3<=ka -> frozenLifts (contactWidth ka) (ka+9) w (target ka 1) ->
 Pnx (front4 ka)<=e -> (p4 (S e)<=Z.of_nat y)%Z ->
 top_budget (highD ka) m (cleared i y) 4 ->
 payable (tuned ka w) (fst z) (snd z) /\
 (p4 (S e)<=2*gap_at (front4 ka) (snd z))%Z /\ ~last_test (highD ka) (fst z) (snd z).
Proof.
 intros z K Gate B Y H.
 pose proof (ample_gap (highD ka) e m i y (lvg4_K ka K) (regA_PL ka 3 K) B Y H) as G.
 split;[apply (marked_payment ka w e m i y K Gate);[unfold Pnx in B;lia|exact Y|exact H]|].
 split;[exact G|exact (excludes_short (highD ka) e _ _ B G)].
Qed.
Theorem wide_block m n irr l R e i y src w :
 let ka:=level n in let D:=highTable ka in let ds:=threeD ka 3 in
 let Q:=start3 m in let top:=cleared i y in
 let out:=outputB 2 D ka irr highMode 8 Q top 63 in
 lifts ka 3 -> lifts3 ka 3 ->
 frozenLifts (contactWidth ka) (ka+9) w (target ka 1) ->
 window ka (indexB irr 8 Q) (waitB irr 8 Q) (63-1+extra3 m) ->
 Pnx (front4 ka)<=e -> (p4 (S e)<=Z.of_nat y)%Z ->
 DatedBoth n irr l R ds 8 highMode Q top src ->
 wide_request ka w D (Q+63) (remB ka irr 8 (Q+63)) e out.
Proof.
 intros ka D ds Q top out L M Gate W B Y Start.
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (rate3 m) as Rate.
 replace (63-1+extra3 m) with (63+(extra3 m-1)) in Rate,W by (unfold extra3;lia).
 destruct (marked_budget 2 n irr l R 3 (ka+7) (ka+8) 3 0 0 0 8 highMode Q
    src (extra3 m-1) 63 (bits3 m) top ltac:(lia) (sizes_ok ka 3 3 K) (high_uniform ka K L M)
    (phase3 m) (request3 m (lowD ka 3) (middle ka 3) (highD ka) (D 3))
    (proj2 (cover3 m)) Rate W eq_refl eq_refl (lvg4_K ka K) Start) as (Fit & H & Eq).
 split;[exact Fit|].
 pose proof (marked_tests ka w e _ i y K Gate B Y H) as T.
 refine (eq_ind_r (fun z=>payable (tuned ka w) (fst z) (snd z) /\
  (p4 (S e)<=2*gap_at (front4 ka) (snd z))%Z /\ ~last_test (highD ka) (fst z) (snd z)) T Eq).
Qed.
