From BusyCoq Require Helper Individual62 TM.
From L3 Require lin3b2_rle lin3c3_marker lin3e203_ret lin3e216_room lin3e221_loop lin3e223_place lin3e227_relay lin3e233_mark lin3e255_depth lin3e25_body lin3e279_rows lin3e281_clear lin3e366_train lin3e371_row lin3e41_tow lin3e525_bridge lin3e525_depth lin3e525_relay lin3e526_join lin3e526_stop lin3e529_room lin3e529_rows lin3e93_sweep lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e41_tow lin3e223_place lin3e227_relay lin3e279_rows lin3e281_clear lin3e203_ret lin3e366_train lin3e371_row lin3c3_marker lin3e25_body lin3e216_room lin3e221_loop lin3e233_mark lin3e255_depth lin3e525_bridge lin3e525_relay lin3e525_depth lin3e526_stop lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque balanceAt lin3e9_inv.btoks.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3b2_rle lin3c3_marker lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e237_value.price3 lin3e257_div.token lin3r13_psi.psi p4.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e190_merge.mass lin3e529_amount.stopMass lin3e529_amount.stopValue lin3e230_cost.thirdGap lin3e366_drop.nextD lin3e366_drop.billD.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e529_send.pricePair lin3e529_send.paidOut lin3e280_gap.coin lin3e258_forecast.forecast bigToken lin3e257_gate.outR.
From L3 Require Import lin3e529_rows lin3e529_room lin3e526_join lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e529_send.paidOut.
Local Opaque quote.
Definition newRows ds ss r e :=
 zoneT ds (cleared ds ss r (Z.to_N (fst (quote ds ss r e)))) [].
Definition replaced ds ss r e h rear R :=
 let z:=sizeD (child_size ds) (e-2) in let cost:=snd (quote ds ss r e) in
 mk6 *> end_train z (Z.to_nat (Z.of_nat h-cost)) rear=den R 0inf.
Definition fundedResult ds ss r e :=
 let z:=sizeD (child_size ds) (e-2) in let pr:=quote ds ss r e in
 (p4 (S z)<=fst pr /\ 0<=snd pr<=power z)%Z.
Theorem restore_all n Fb R Q ds ss e h rear c :
 let ka:=level n in let i:=20+8*Q in let t:=3+2*Q in
 let r:=balanceAt ka i t in let z:=sizeD (child_size ds) (e-2) in
 roomAt n Q -> scales3 (child_size ds) (e-2) ->
 stored e h rear R -> Fin rear -> (2*power z<=Z.of_nat h)%Z ->
 atShort n Fb R Q ds ss c ->
 fundedResult ds ss r e /\
 exists dst T, c -[tm]->+ dst /\ replaced ds ss r e h rear T /\
 freeAt n Fb T (S Q) (newRows ds ss r e) dst.
Proof.
 intros ka i t r z D Scale Store Tail Budget (s & m & C & Stop).
 destruct (settle ds ss r s m _ e h rear R c Scale Store Budget Stop)
   as (v & f & Bs & (Lo & Val & Cost & Paid) & Ge & Run & Gap).
 fold z in Lo,Cost,Run. split;[unfold fundedResult;fold z;rewrite <-Val;auto|].
 assert (V:3<=v).
 { pose proof (compare_p4 1 (S z) ltac:(lia)) as B. change (4<=p4 (S z))%Z in B. lia. }
 assert (F:Fin (mk6 *> end_train z f rear)).
 { unfold end_train. apply Fin_app. apply Fin_pow. apply Fin_trainR.
   apply Fin_app. apply Fin_pow. exact Tail. }
 destruct F as (T & E). specialize (Gap T (upperP ka)). rewrite <-E in Gap.
 destruct (shift_room n Fb Q s m Bs v _ T _ D C Ge V Gap) as (dst & Path & Out).
 exists dst,T. split;[exact (evstep_progress_trans _ _ _ _ Run Path)|].
 split.
 - unfold replaced. fold z. rewrite <-Paid,Nat2Z.id. exact E.
 - unfold newRows. rewrite <-Val. replace (Z.to_N (Z.of_nat v)) with (N.of_nat v) by lia.
   exact Out.
Qed.
Theorem depth_restart depth n Fb R Q q z d ds row t c e h rear :
 let ka:=level n in let J:=Q+q in let p:=child_size (d::ds) in
 let r:=balanceAt ka (20+8*J) (3+2*J) in
 3<=depth -> q<turns depth -> roomAt n J ->
 bills ka Q q z (zoneT (d::ds) (row::t) []) ->
 dP d=upperP ka -> stops d ds row t r ->
 scales3 p (e-2) -> stored e h rear R -> Fin rear ->
 (2*power (sizeD p (e-2))<=Z.of_nat h)%Z ->
 freeAt n Fb R Q z c ->
 fundedResult (d::ds) (row::t) r e /\
 exists dst T, c -[tm]->+ dst /\ replaced (d::ds) (row::t) r e h rear T /\
 freeAt n Fb T (S J) (newRows (d::ds) (row::t) r e) dst.
Proof.
 intros ka J p r D I M U E V L T F B H.
 destruct (proj2 (depth_with_short depth D) n Fb R Q q z d ds row t c I
   (fun _=>earlier_room n (J-1) J ltac:(lia) M) U E V H) as (mid & P & X).
 destruct (restore_all n Fb R J (d::ds) (row::t) e h rear mid M L T F B X)
   as [Y (dst & R' & Path & A & Out)].
 split;[exact Y|]. exists dst,R'. exact (conj (progress_trans _ _ _ _ P Path) (conj A Out)).
Qed.
