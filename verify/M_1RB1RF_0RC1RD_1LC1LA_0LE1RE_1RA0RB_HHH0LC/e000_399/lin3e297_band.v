From L3 Require lin3e20_zone lin3e213_train lin3e214_end lin3e216_room lin3e229_hit lin3e230_cost lin3e257_div lin3e257_gate lin3e258_forecast lin3e273_local lin3e277_rows lin3e292_choose lin3e292_price lin3e292_room lin3e292_send lin3e297_interval lin3e297_train lin3e297_weight lin3e41_tow lin3e42_fast lin3e93_sweep.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e213_train lin3e214_end lin3e216_room lin3e229_hit lin3e230_cost lin3e42_fast lin3e41_tow lin3e20_zone lin3e257_div lin3e292_room lin3e292_choose lin3e292_price lin3e292_send.
Import ListNotations.
From L3 Require Import lin3e297_weight lin3e257_gate lin3e258_forecast lin3e273_local lin3e297_train lin3e297_interval lin3e277_rows lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition between_sizes P p (G:N) :=
 let q:=S (Pnx P) in p4 (p+q)<=Z.of_N G<=8192*p4 (p+q).
Local Opaque p4 reading weight lin3e292_return.backValue.
Theorem returned_band P x g G p :
 let q:=S (Pnx P) in
 RegA P -> 4*x<=4^Z.of_nat P -> 0<=hitValue P x (Z.of_N g) ->
 4*hitValue P x (Z.of_N g)<=p4 (2*S P+2) ->
 2*Z.of_N G<p4 q -> separation q p ->
 between_sizes P p (amount P x g G p-2)%N.
Proof.
 intros q R X V H B A.
 pose proof (narrow_read _ _ _ _ R V H B) as M.
 pose proof (weight_limit _ _ _ _ R X V B) as W.
 set (I:=reading P x g G) in *.
 pose proof (back_large (parity I) _ _ _ (weight P x g G) A M) as L.
 pose proof (back_ceiling (parity I) _ _ _ _ A M W) as U.
 unfold between_sizes,amount,returned. fold I q. lia.
Qed.
Lemma intermediate P p G u :
 let q:=S (Pnx P) in separation q p -> between_sizes P p G ->
 Z.of_N G-9*p4 q<=u<=Z.of_N G+p4 P ->
 8*p4 q<u<200*p4 (Pnx P+Pnx P) /\ p4 (p+q)<=2*u<=16386*p4 (p+q).
Proof.
 intros q [H [L T]] B V. unfold between_sizes in B. fold q in B.
 pose proof (compare_p4 (3+q) (p+q) ltac:(lia)) as A.
 pose proof (compare_p4 (3+(p+q)) (Pnx P+Pnx P) ltac:(unfold q in *;lia)) as C.
 pose proof (compare_p4 P q ltac:(unfold q,Pnx;lia)) as D.
 rewrite p4plus in A,C. change (p4 3) with 64 in A,C.
 pose proof (four_pos q). lia.
Qed.
Local Opaque bill outR thirdGap.
Lemma short_offer d r v : RegA (dP d) -> payable d r v ->
 lin3e277_rows.last_test d r v -> 2*forecast d r v<p4 (S (Pnx (dP d))).
Proof.
 destruct v as [[[n G] [g|]] [gf|]];try solve [intros _ _ H;contradiction].
 intros R [_ [[X [Y _]] _]] [_ [_ S0]].
 change (2*(thirdGap (dP d) gf-bill (dP d) (outR d r n) g/15)<p4 (S (Pnx (dP d)))).
 pose proof (bill_interval _ _ _ R X Y). lia.
Qed.
