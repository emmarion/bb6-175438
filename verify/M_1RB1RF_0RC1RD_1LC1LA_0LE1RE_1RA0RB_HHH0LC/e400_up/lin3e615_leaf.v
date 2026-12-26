From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e213_train lin3e41_tow lin3e42_fast lin3e34_tr lin3e288_class lin3e551_read lin3e552_start lin3e558_quiet lin3e569_track lin3e570_row lin3e570_slots lin3e570_lift lin3e552_scan lin3e93_sweep lin3e614_save lin3e615_edit lin3e227_room lin3e214_end lin3e216_room.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4.
Lemma credit_stock d v :
 RegA (dP d) -> LvD d -> wideCredit (dP d) v ->
 (B0of (dP d) (dM d)<=Z.of_N (N.of_nat v))%Z.
Proof.
 intros R D U. apply large_B0;[exact R|exact (max_width d D)|].
 set (P:=dP d) in *. unfold wideCredit in U.
 assert (L:6+(P+P)<=4+PEof (Pnx P)) by (unfold PEof,Pnx;lia).
 pose proof (Z.le_trans _ _ _ (compare_p4 _ _ L) U) as T.
 rewrite !p4plus in T. change (p4 6) with 4096%Z in T.
 pose proof (four_pos (P+P)) as M. rewrite p4plus in M. lia.
Qed.
Theorem paid_slots d r z w v :
 RegA (dP d) -> LvD d -> wideCredit (dP d) v ->
 present d r 4 z -> observed (dP d) (rowIn d r 4) z w -> tl w=[] ->
 emptySlots d r 5 (N.of_nat v) (paidRows v w) [].
Proof.
 intros R D U A O T.
 pose proof (credit_stock d v R D U) as M.
 assert (V:observed (dP d) (rowIn d r 4) z (paidRows v w) /\
    stocked (dP d) (dM d) (paidRows v w) /\
    (exists m,visible (paidRows v w)=(m,N.of_nat v,None,None)) /\ tl (paidRows v w)=[]).
 { pose proof (proj2 (proj1 A)) as H.
   remember (dP d) as P. remember (rowIn d r 4) as x.
   destruct O as [G a|f rs G b t F g c u E B|f rs G g b t F c u E B].
   - unfold exactCount in H. discriminate.
   - unfold exactCount in H. rewrite visible_row in H. cbn [spare] in H. lia.
   - change (u=[]) in T. subst u. rewrite paid_leaf.
     split;[exact (keeping _ _ f _ _ _ _ _ _ _ _ E B)|].
     split;[apply give_stock;exact M|]. rewrite visible_row.
     split;[eexists;reflexivity|reflexivity]. }
 destruct V as (Y & S0a & W & E).
 pose proof (hold_row d r 4 z _ (proj1 (proj2 D)) A Y S0a) as B.
 exact (conj B (conj (row_clock _ _ _ _ _ B W) E)).
Qed.
