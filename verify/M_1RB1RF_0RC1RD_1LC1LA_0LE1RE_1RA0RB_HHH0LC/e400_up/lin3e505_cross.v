From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e8_arith lin3e9_unit lin3e9_inv lin3e12_inv2 lin3e11_inv lin3e32_lv2.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e34_tr lin3e503_land.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition legal P lo M r rs :=
 Forall (fun x=>lo<=x<=M) rs /\
 Forall (fun x=>lo<=x<=M /\ full_land P (Z.to_N x)) (newL P r rs).
Lemma land_all P lo M r gs G :
 (3<=P)%nat -> 0<=lo -> (4096<=G)%N -> Forall (fun x=>(4096<=x)%N) gs ->
 Forall (fun x=>lo<=x<=M /\ full_land P (Z.to_N x)) (trR (KR P) r (map gz gs)) ->
 CrossZ2 P r (gs++[G]).
Proof.
 intros K L H B. revert r. induction B as [|g gs Hp _ IH];intros r T;
 cbn [map trR] in T;destruct (Forall_inv T) as ([D _] & A);
 split;[lia| |lia|];split;try (apply full_land_sound;assumption).
 - exact (conj H I).
 - split;[exact Hp|]. apply IH. exact (Forall_inv_tail T).
Qed.
Lemma legal_cross P lo M r rs G :
 (3<=P)%nat -> 0<=lo ->
 (forall x, lo<=x<=M -> 4100<=KR P+4-3*x) ->
 legal P lo M r rs -> (4096<=G)%N ->
 let l:=newL P r rs in
 CrossZ2 P r (gapsOf P rs++[G]) /\
 trR (KR P) r (map gz (gapsOf P rs))=l /\
 rAt (KR P) r (map gz (gapsOf P rs))=last l 0 /\
 lo<=last l 0<=M /\
 removelast (trR (KR P) r (map gz (gapsOf P rs++[G])))=l /\
 rAt (KR P) r (map gz (gapsOf P rs++[G]))=gz G+4*last l 0-KR P.
Proof.
 intros K L F (B & T) H l.
 assert (E:map gz (gapsOf P rs)=map (gOut (KR P)) rs).
 { unfold gapsOf. rewrite map_map. apply map_ext_in. intros x X.
   apply Forall_forall with (x:=x) in B;[|exact X]. specialize (F x B).
   unfold gz,gOut. rewrite Z2N.id by lia. lia. }
 assert (Y:rAt (KR P) r (map gz (gapsOf P rs))=last l 0)
  by (rewrite E;unfold l,newL;symmetry;apply trR_last).
 split.
 - apply (land_all P lo M);try assumption.
   + unfold gapsOf. rewrite Forall_map. eapply Forall_impl;[|exact B].
     intros x X. specialize (F x X). lia.
   + rewrite E. exact T.
 - split;[rewrite E;reflexivity|]. split;[exact Y|]. split.
   + assert (Ne:l<>[]) by (unfold l,newL;destruct rs;discriminate).
     exact (proj1 (Forall_last_ne _ 0 l T Ne)).
   + split;rewrite map_app;cbn [map].
     * rewrite lin3e11_inv.trR_snoc,E. reflexivity.
     * rewrite lin3e32_lv2.rAt_snoc,Y. reflexivity.
Qed.
