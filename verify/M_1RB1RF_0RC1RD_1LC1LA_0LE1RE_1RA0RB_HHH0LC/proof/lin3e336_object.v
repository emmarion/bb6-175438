From L3 Require Import e111_to_e612_bound e331_pack_to_pack e48_to_e88_norm e51_to_e111_item.
From Coq Require Import Arith ZArith Lia List NArith.
From L3 Require lin3e123_chk lin3e0_fastphi.
Import lin3e123_tg lin3e123_chk lin3e111_item lin3e331_unit lin3e0_fastphi lin3e51_vseg.
Import ListNotations.
Local Open Scope bool_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition row_class P j :=
 JOc (OAb (repeat (GBm 3 (2*Z.of_nat P+4) (2*Z.of_nat P+5)) j ++
    [DBt 1 (N.of_nat P); DBt 0 1]) 3 (2*Z.of_nat P+2) (2*Z.of_nat P+3)).
Definition pack_row P gs g :=
 XO (toS (packA (gs++[(6*LpF P)%N]) P g)).
Lemma class_rest P : (1<=P)%nat ->
 segsOK ([(6*LpF P)%N]++expand (unit_segs P))
   (map toSeg [DBt 1 (N.of_nat P); DBt 0 1]).
Proof.
 intros B. destruct P as [|p]; [lia|].
 unfold unit_segs. replace (S p-1)%nat with p by lia.
 cbn [map toSeg]. rewrite Nat2N.id.
 change (N.to_nat 0) with 0%nat. change (N.to_nat 1) with 1%nat.
 cbn [segsOK]. exists (dsegN 0 1). split.
 - cbn [expand exps]. rewrite app_nil_r. reflexivity.
 - exists []. rewrite app_nil_r. split;reflexivity.
Qed.
Lemma mark_segments gs P : (1<=P)%nat ->
 Forall (fun g=>inGZ g (3%nat,2^(2*Z.of_nat P+4),2^(2*Z.of_nat P+5))) gs ->
 segsOK ((gs++[(6*LpF P)%N])++expand (unit_segs P))
   (map toSeg (repeat (GBm 3 (2*Z.of_nat P+4) (2*Z.of_nat P+5)) (length gs)
     ++ [DBt 1 (N.of_nat P); DBt 0 1])).
Proof.
 intros B H. induction H as [|g gs M H IH]; [exact (class_rest P B)|].
 cbn [length repeat app map toSeg segsOK]. exists g,((gs++[(6*LpF P)%N])++expand (unit_segs P)).
 exact (conj eq_refl (conj M IH)).
Qed.
Lemma match_row P gs g : (1<=P)%nat ->
 Forall (fun y=>inGZ y (3%nat,2^(2*Z.of_nat P+4),2^(2*Z.of_nat P+5))) gs ->
 inGZ g (3%nat,2^(2*Z.of_nat P+2),2^(2*Z.of_nat P+3)) ->
 inItB (pack_row P gs g) (toIt (row_class P (length gs))).
Proof.
 intros B M E. unfold pack_row,packA,row_class. cbn [toS toIt toOb inItB inOB].
 rewrite combined,explicit_gaps. exact (conj (mark_segments gs P B M) E).
Qed.
