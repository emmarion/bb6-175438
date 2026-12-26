From Coq Require Import Arith ZArith Lia List NArith.
Import ListNotations.
From L3 Require Import lin3e123_tg lin3e123_chk lin3e331_unit lin3e0_fastphi lin3e51_vseg lin3e336_object lin3e462_plan.
Local Open Scope bool_scope.
Local Open Scope Z_scope.
Lemma band_segments gs P : (1<=P)%nat ->
 Forall (fun g=>inGZ g (3%nat,2^(2*Z.of_nat P+3),2^(2*Z.of_nat P+5))) gs ->
 segsOK ((gs++[(6*LpF P)%N])++expand (unit_segs P))
   (map toSeg (repeat (GBm 3 (2*Z.of_nat P+3) (2*Z.of_nat P+5)) (length gs)
     ++ [DBt 1 (N.of_nat P); DBt 0 1])).
Proof.
 intros B H. induction H as [|g gs M H IH]; [exact (class_rest P B)|].
 cbn [length repeat app map toSeg segsOK]. exists g,((gs++[(6*LpF P)%N])++expand (unit_segs P)).
 exact (conj eq_refl (conj M IH)).
Qed.
Lemma band_match P gs g : (1<=P)%nat ->
 Forall (fun y=>inGZ y (3%nat,2^(2*Z.of_nat P+3),2^(2*Z.of_nat P+5))) gs ->
 inGZ g (3%nat,2^(2*Z.of_nat P+3),2^(2*Z.of_nat P+4)) ->
 inItB (pack_row P gs g) (toIt (band_row P (length gs))).
Proof.
 intros B M E. unfold pack_row,packA,band_row. cbn [toS toIt toOb inItB inOB].
 rewrite combined,explicit_gaps. exact (conj (band_segments gs P B M) E).
Qed.
