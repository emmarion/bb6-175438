From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e40_w4 lin3e41_tow lin3e221_loop lin3e262_seed.
Import ListNotations.
From L3 Require Import lin3e257_jump lin3e390_depth lin3e245_window lin3e372_entry lin3e388_link lin3e389_date lin3e390_guard lin3e228_loop lin3e374_dates lin3e273_local lin3e392_tune lin3e257_measured lin3e411_clock lin3e412_range lin3e412_budget lin3e391_top lin3e391_column lin3e413_row lin3e416_link lin3e417_pass lin3e417_tower lin3e418_count.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque top_input jumpR outputB column_input joins_next payable.
Lemma same_weight cl P h c a b l M t u x i j k r :
 weight (mkLd cl P h c a b l M t u x 0 0 0) r=
 weight (mkLd cl P h c a b l M t u x i j k) r.
Proof. reflexivity. Qed.
Lemma tune_weight ka w r :
 weight (highD ka) r=weight (tuned ka w) r.
Proof. apply same_weight. Qed.
Lemma paid_link ka w r i y :
 let d:=tuned ka w in let top:=cleared i y in
 let z:=jumpR d r top 3 in
 3<=ka -> 1<=i -> top_budget (highD ka) r top 4 ->
 (2^marker_bits ka i|weight (highD ka) r)%Z ->
 payable d (fst z) (snd z) -> joins_next d (highTable ka 3) (fst z) (snd z).
Proof.
 intros d top z K L H B. destruct i as [|i];[lia|].
 rewrite (tune_weight ka w r) in B.
 refine (marked_link ka w r i y K (tune_four ka w r top H) _).
 exact B.
Qed.
Theorem block_link m n irr l R i y src w :
 let ka:=level n in let D:=highTable ka in let ds:=threeD ka 3 in
 let Q:=start3 m in let top:=cleared i y in
 let out:=outputB 2 D ka irr highMode 8 Q top 63 in
 1<=m -> initialTests n -> lifts3 ka 3 ->
 window ka (indexB irr 8 Q) (waitB irr 8 Q) (63-1+extra3 m) ->
 DatedBoth n irr l R ds 8 highMode Q top src ->
 let x:=column_input 2 D highMode (Q+63) (remB ka irr 8 (Q+63)) in
 payable (tuned ka w) x out -> joins_next (tuned ka w) (D 3) x out.
Proof.
 intros ka D ds Q top out P Test M W Start x Pay.
 pose proof (proj2 Test) as L.
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (rate3 m) as Rate.
 replace (63-1+extra3 m) with (63+(extra3 m-1)) in Rate,W by (unfold extra3;lia).
 destruct (marked_budget 2 n irr l R 3 (ka+7) (ka+8) 3 0 0 0 8 highMode Q
    src (extra3 m-1) 63 (bits3 m) top ltac:(lia) (sizes_ok ka 3 3 K) (high_uniform ka K L M)
    (phase3 m) (request3 m (lowD ka 3) (middle ka 3) (highD ka) (D 3))
    (proj2 (cover3 m)) Rate W eq_refl eq_refl (lvg4_K ka K) Start) as (Fit & H & Eq).
 pose proof (dated_digits m n irr l R top src Test Start) as Dig.
 pose proof (counted_start m n irr l R i y src Start) as Count.
 fold ka D Q in Dig. rewrite <-Count in Dig.
 set (u:=top_input 2 D highMode Q (remB ka irr 8 Q)) in *.
 assert (J:(x,out)=jumpR (tuned ka w) u top 3).
 { rewrite <-(tune_jump ka w u top). exact Eq. }
 assert (A:forall z, z=jumpR (tuned ka w) u top 3 ->
    payable (tuned ka w) (fst z) (snd z) ->
    joins_next (tuned ka w) (D 3) (fst z) (snd z)).
 { intros z ->. exact (paid_link ka w u i y K ltac:(lia) H Dig). }
 exact (A _ J Pay).
Qed.
