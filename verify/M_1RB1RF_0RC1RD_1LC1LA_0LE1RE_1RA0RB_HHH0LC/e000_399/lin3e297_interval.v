From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e213_train lin3e214_end lin3e229_hit lin3e230_cost lin3e38_lvk lin3e39_sz lin3e42_fast lin3e41_tow lin3e20_zone lin3e237_value lin3e257_div lin3e274_fee lin3e274_return lin3e233_middle lin3e288_reserve.
Import ListNotations.
From L3 Require Import lin3e273_local lin3e297_saved lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque price3.
Lemma bill_interval P x g :
 RegA P -> 0<=hitValue P x (Z.of_N g) ->
 2*hitValue P x (Z.of_N g)<=5*4^Z.of_nat (2*S P+2) ->
 0<=bill P x g/15<=8*p4 (S (Pnx P)).
Proof.
 intros R L U.
 pose proof (bill_lower _ _ _ R U).
 pose proof (four_pos (Pnx P)). split;[lia|].
 destruct R as [C [_ D]].
 assert (E:phi3 P 0= -(28*Z.of_nat P+77)) by exact (psiO0_R P C D).
 assert (F:final3 P=4) by exact (uEcQ_R P C D).
 pose proof (proj2 (exact_fees P x g)) as B.
 unfold hitValue in L.
 assert (Hi:price3 P x g<=88*p4 (S (Pnx P))) by exact (high_ceiling _ _ L).
 pose proof (lin3e38_lvk.p4_lin (S (Pnx P)) ltac:(unfold Pnx;lia)) as X.
 rewrite <-p4_eq in X. unfold bill in B |- *. unfold Pnx in *. lia.
Qed.
Lemma issue_limits d G a b x g :
 let P:=dP d in let q:=S (Pnx P) in
 RegA P -> 0<=a -> 0<=b -> 4*b<=4^Z.of_nat P ->
 lin3e273_local.landing d x g ->
 Z.of_N G-9*p4 q<=thirdGap P (save P G a b)-bill P x g/15<=Z.of_N G+4*a.
Proof.
 intros P q R A B U [H [L _]].
 pose proof (saved_bounds P G a b R A B U) as Sav.
 pose proof (bill_interval P x g R H L).
 pose proof (next_scale P). unfold q. rewrite p4plus in Sav. lia.
Qed.
