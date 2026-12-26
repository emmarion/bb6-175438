From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e40_w4 lin3e42_fast lin3e221_loop lin3e251_deposit lin3e262_seed lin3e368_opening lin3e386_fund.
Import ListNotations.
From L3 Require Import lin3e257_jump lin3e258_forecast lin3e390_depth lin3e245_window lin3e372_entry lin3e388_link lin3e389_date lin3e390_guard lin3e394_scale lin3e401_scale lin3e409_rows lin3e228_loop lin3e374_dates lin3e273_local lin3e392_tune lin3e257_forget lin3e257_measured lin3e411_clock lin3e412_range lin3e412_budget lin3e391_top lin3e20_zone lin3e391_column lin3e391_margin lin3e413_row lin3e423_amount lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma return_separation n p :
 let ka:=level n in let P:=Pnx (front4 ka) in let h:=height (threeD ka 3) (returnSize n) p in
 branch n=false -> far_scale (acrossSize n) p ->
 P+P+7<=h /\ h+3<=Pnx P.
Proof.
 intros ka P h Br F. split;[exact (reserve_after n p Br F)|].
 change (S (p+S (acrossSize n))+3<=Pnx P).
 destruct F as (_ & _ & B). rewrite (across_size n Br) in B |- *.
 pose proof (proj1 (proj2 (return_spacing n Br))) as A.
 change (returnSize n+3<=P) in A. change (outgoing n) with (S P) in B |- *.
 unfold Pnx. lia.
Qed.
Local Opaque jumpR outputB column_input top_input forecast.
Theorem block_offer m n irr l R i y src w h :
 let ka:=level n in let D:=highTable ka in let ds:=threeD ka 3 in
 let Q:=start3 m in let top:=cleared i y in
 let out:=outputB 2 D ka irr highMode 8 Q top 63 in
 1<=m -> initialTests n -> lifts3 ka 3 ->
 window ka (indexB irr 8 Q) (waitB irr 8 Q) (63-1+extra3 m) ->
 DatedBoth n irr l R ds 8 highMode Q top src ->
 let x:=column_input 2 D highMode (Q+63) (remB ka irr 8 (Q+63)) in
 Pnx (front4 ka)+4<=h -> (p4 (S h)<=Z.of_nat y-2)%Z -> (Z.of_nat y<=16*p4 h)%Z ->
 phaseR out=3 -> payable (tuned ka w) x out -> offer_band h (forecast (tuned ka w) x out).
Proof.
 intros ka D ds Q top out P Test M W Start x Room Min Max Phase Pay.
 pose proof (proj2 Test) as L.
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (rate3 m) as Rate.
 replace (63-1+extra3 m) with (63+(extra3 m-1)) in Rate,W by (unfold extra3;lia).
 destruct (marked_budget 2 n irr l R 3 (ka+7) (ka+8) 3 0 0 0 8 highMode Q
    src (extra3 m-1) 63 (bits3 m) top ltac:(lia) (sizes_ok ka 3 3 K) (high_uniform ka K L M)
    (phase3 m) (request3 m (lowD ka 3) (middle ka 3) (highD ka) (D 3))
    (proj2 (cover3 m)) Rate W eq_refl eq_refl (lvg4_K ka K) Start) as (Fit & H & Eq).
 set (u:=top_input 2 D highMode Q (remB ka irr 8 Q)) in *.
 assert (J:(x,out)=jumpR (tuned ka w) u top 3).
 { rewrite <-(tune_jump ka w u top). exact Eq. }
 refine (marked_offer (tuned ka w) u i y x out h (lvg4_K ka K) (regA_PL ka 3 K)
   Room Min Max (tune_four ka w u top H) _ Phase Pay).
 unfold top in J. rewrite <-J. reflexivity.
Qed.
