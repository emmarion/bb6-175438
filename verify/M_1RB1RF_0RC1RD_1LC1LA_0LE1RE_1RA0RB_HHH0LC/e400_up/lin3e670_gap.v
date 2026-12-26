From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e227_upper lin3e41_tow lin3e570_row lin3e573_order lin3e594_pass lin3e594_prefix lin3e664_solid lin3e9_inv lin3e34_tr lin3e530_ledger.
Import ListNotations.
From L3 Require Import lin3e9_unit lin3e11_inv lin3e32_lv2 lin3e8_arith lin3e15_cross lin3e558_quiet.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR.
Lemma empty_stock d G b rs t :
 let P:=dP d in
 LvD d -> stocked P (dM d) (lvOf P (rs,G,None,b)::t) ->
 (4096<=G)%N /\ (KR P+tollL P+4104<=Z.of_N G)%Z.
Proof.
 intros P D H. apply read_stock in H.
 destruct D as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & K & _).
 change (0<=KR P+tollL P)%Z in K.
 destruct b.
 - change (KR P+tollL P+4104<=Z.of_N G)%Z in H. lia.
 - change (B0of P (dM d)<=Z.of_N G)%Z in H.
   unfold B0of in H. fold (tollL P) in H. lia.
Qed.
Lemma cross_extra d r u m G :
 let P:=dP d in let a:=rowIn d r u in let gs:=passGaps d r u m in
 LvD d -> intact d r u m -> m<=u -> paidSteps d r u (S m) -> (4096<=G)%N ->
 CrossG [dcl d] P a (gs++[G]) /\
 rAt (KR P) a (List.map gz (gs++[G]))=(gz G+4*valueAt d r u m-KR P)%Z /\
 removelast (trR (KR P) a (List.map gz (gs++[G])))=saved d r (S u) (S m).
Proof.
 intros P a gs D I H Pay G0.
 destruct (solid_record d r u m D I H) as [V W]. fold P a gs in V,W.
 destruct (Pay m (le_n _)) as [X Test].
 split.
 - apply partial_scan.
   + apply Forall_app. split;[exact (proj2 (solid_gaps _ _ _ _ D I))|].
     constructor;[exact G0|constructor].
   + rewrite map_app. cbn [List.map]. rewrite lin3e11_inv.trR_snoc,lin3e32_lv2.trR_split,W,V.
     apply Forall_app. split.
     * rewrite Forall_map,Forall_forall. intros i J. apply in_seq in J. apply Pay. lia.
     * constructor;[exact (conj X Test)|constructor].
 - rewrite map_app. cbn [List.map]. rewrite lin3e32_lv2.rAt_snoc,lin3e11_inv.trR_snoc.
   split;[now rewrite V|].
   rewrite lin3e32_lv2.trR_split,W,V. unfold saved,ledger,tagged.
   rewrite seq_S,map_app. replace (S u-1) with u by lia. reflexivity.
Qed.
Local Transparent tollL.
