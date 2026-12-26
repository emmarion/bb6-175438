From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e16_res lin3e35_kap lin3e78_old lin3e137_cnt lin3m2_ahalf.
Import ListNotations.
From L3 Require Import lin3e216_room lin3e361_train lin3e361_zero lin3e9_inv lin3e484_both lin3e212_merge lin3e360_open lin3e361_end lin3e362_room lin3e484_place lin3e362_count lin3e485_pair lin3e485_same lin3e485_clock lin3e486_front lin3e486_cross lin3e220_merge lin3e20_zone lin3e213_pair lin3e487_pair lin3e365_merge lin3e490_anchor lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem spend_saved m Fb R v h c b :
 let ka:=S m+2 in
 6<=ka -> saved ka v c b ->
 let g:=gap_at_six ka in
 4100<=reserve10 ka /\
 at_eight m Fb R b h -[tm]->+
 pair_paid ka 8 (from_index m Fb 10) (reserve10 ka) (frozen10 m R g b h).
Proof.
 intros ka K (_ & _ & _ & F & _ & E & _) g.
 fold g in F,E.
 destruct (counter_exact _ _ _ F E) as (Y & T).
 change (29*p4 (tailSize (PK ka))<=start_count ka)%Z in T.
 destruct (payment _ K T) as (P & W & G).
 split.
 { pose proof (compare_p4 6 (tailSize (PK ka)) ltac:(unfold tailSize;destruct F;lia)) as D.
   change (4096<=p4 (tailSize (PK ka)))%Z in D. lia. }
 pose proof (place_early ka 6 (from_index m Fb 10) _ _ (frozen10 m R g b h)
    ltac:(lia) (le_n 6) ltac:(lia) P W) as Run.
 assert (J:from_index m Fb 8=
    resN (from_index m Fb 10) [lin3e78_old.chk ka 8;lin3e78_old.chk ka 9]).
 { unfold from_index. replace (cntA m false-8) with (S (S (cntA m false-10)))
   by (pose proof (kL_ge m);unfold cntA;destruct (Nat.even m);lia). reflexivity. }
 change (Z.of_nat (countE (PK ka) g b)=start_count ka) in Y.
 change (6+2) with 8 in Run. rewrite <-J,<-Y,Nat2Z.id in Run.
 rewrite (walkS_chr _ _ (N.of_nat (5+countE (PK ka) g b)) _ (3+countE (PK ka) g b)
   ltac:(rewrite Nat2N.id;lia)) in Run.
 change (btoks [Z.to_N (amount ka 6)]) with [2;N.to_nat (Z.to_N (amount ka 6))] in Run.
 replace (N.to_nat (Z.to_N (amount ka 6))) with (Z.to_nat (amount ka 6)) in Run by lia.
 exact Run.
Qed.
Theorem saved_merge m Fb R v h c b :
 let ka:=S m+2 in
 6<=ka -> saved ka v c b ->
 let g:=gap_at_six ka in let w:=reserve10 ka in
 4100<=w /\ exists rho u, paidM ka 10 3 rho u /\
 at_eight m Fb R b h -[tm]->+
 mergedM ka (from_index m Fb 12) (kept_at ka 10) w
    (WOv (sizeM ka) *> [S0]^^(remainE (PK ka) g b) *> suffix12 m R h) rho u.
Proof.
 intros ka K X g w.
 destruct (spend_saved m Fb R v h c b K X) as (W & Path).
 fold ka g w in Path.
 assert (J:from_index m Fb 10=two_in ka 8 (from_index m Fb 12)).
 { unfold from_index. replace (cntA m false-10) with (S (S (cntA m false-12)))
   by (pose proof (kL_ge m);unfold cntA;destruct (Nat.even m);lia). reflexivity. }
 rewrite J in Path. split;[exact W|].
 destruct (merge_pair ka 8 (from_index m Fb 12) w (frozen10 m R g b h) K (le_n 8) ltac:(lia) W)
   as (rho & u & T & Run).
 exists rho,u. split;[exact T|].
 assert (E:sizeE (PK ka)=sizeM ka) by (unfold sizeE,tailSize,sizeM,PEof;lia).
 rewrite <-E. eapply progress_trans;[exact Path|exact Run].
Qed.
