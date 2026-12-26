From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e213_train lin3e214_end lin3e216_room lin3e20_zone lin3e42_fast lin3e229_hit lin3e230_cost lin3e274_return lin3e288_reserve lin3e297_saved lin3e297_interval lin3e525_tick lin3e536_flow lin3e613_wide lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4.
Definition wideCredit P v := p4 (4+PEof (Pnx P))<=Z.of_nat v.
Lemma save_room P v a b x g :
 let C:=Pnx P in let G:=save P (N.of_nat v) a b in let u:=further P x g G in
 RegA P -> wideCredit P v -> 0<=a -> 0<=b -> 4*b<=4^Z.of_nat P ->
 0<=hitValue P x (Z.of_N g) -> 2*hitValue P x (Z.of_N g)<=5*4^Z.of_nat (2*S P+2) ->
 0<=thirdGap P G /\ ~narrowSeed C u /\ 2048*p4 (C+C)<=u.
Proof.
 intros C G u R L A B U H V. unfold wideCredit in L.
 pose proof (wide_save P v R (Z.le_trans _ _ _ (compare_p4 (S (PEof (Pnx P))) (4+PEof (Pnx P)) ltac:(lia)) L)
   a b x g A B U H V) as [_ N].
 pose proof (saved_bounds P (N.of_nat v) a b R A B U) as M. rewrite p4plus in M. fold G in M.
 pose proof (lin3e274_return.next_scale P) as E.
 pose proof (bill_interval _ _ _ R H V) as F.
 assert (J:(S C<=C+C)%nat) by (unfold C,Pnx;lia).
 pose proof (compare_p4 _ _ J) as O.
 replace (4+PEof (Pnx P))%nat with (8+(C+C))%nat in L by (unfold C,PEof;lia).
 rewrite p4plus in L. change (p4 8) with 65536 in L.
 pose proof (four_pos (C+C)). fold C in E,F.
 split;[lia|]. split;[exact N|unfold u,further;lia].
Qed.
