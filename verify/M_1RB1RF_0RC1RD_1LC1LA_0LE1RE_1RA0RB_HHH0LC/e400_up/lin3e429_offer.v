From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e42_fast lin3e216_room lin3e213_train.
Import ListNotations.
From L3 Require Import lin3e257_jump lin3e258_forecast lin3e391_top lin3e391_narrow lin3e214_end lin3e412_range lin3e423_amount lin3e292_room lin3e429_limit lin3e366_train lin3e233_train lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem cleared_offer d r i v span :
 let P:=dP d in let Q:=Pnx P in let f:=sizeD (S Q) span in
 let z:=jumpR d r (cleared i v) 3 in
 LvD d -> RegA P -> RegA Q -> separation (S Q) span ->
 p4 f<=4*Z.of_nat (v-2) -> Z.of_nat v<=4*p4 f ->
 top_budget d r (cleared i v) 4 ->
 narrow d (fst z) (snd z) /\ loose_offer Q (forecast d (fst z) (snd z)).
Proof.
 intros P Q f z L A B S0 Min Max T.
 pose proof (cleared_narrow _ _ _ _ L A T) as H.
 split;[exact H|].
 pose proof (narrow_bill _ _ _ A H) as Bill.
 pose proof (marked_interval _ _ _ _ L A T) as Gap.
 cbv zeta in Bill,Gap. fold z P Q in Bill,Gap.
 pose proof (compare_p4 (P+P) (S Q) ltac:(unfold Q,Pnx;lia)) as Small.
 pose proof (compare_p4 P (span+S Q) ltac:(unfold Q,Pnx;lia)) as Mid.
 pose proof (four_pos (S Q)).
 apply (loose_bounds Q span _ B S0).
 - pose proof (compare_p4 (9+S Q) f ltac:(unfold f,sizeD,z3;unfold separation in S0;lia)) as Large.
   rewrite p4plus in Large. change (p4 9) with 262144 in Large. lia.
 - replace f with (5+(span+S Q))%nat in Max by (unfold f,sizeD,z3;lia).
   rewrite p4plus in Max. change (p4 5) with 1024 in Max. lia.
Qed.
