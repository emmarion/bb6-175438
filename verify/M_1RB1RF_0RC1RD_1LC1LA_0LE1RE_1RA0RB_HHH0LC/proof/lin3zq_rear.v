(* What level 5 uses of the room on its right (rear): two bounds and the class mod 4. No digit of it is needed. *)
From Coq Require Import NArith ZArith Lia.
Local Open Scope N_scope.
Definition cap5 : N := N.shiftl 1 2100000.
Record rear_ok (rear : N) : Prop := {
 rear_low : N.shiftl 1 2000000<=rear;
 rear_high : rear<=cap5;
 rear_four : (Z.of_N rear mod 4=0)%Z }.
Lemma at_least rear k : rear_ok rear -> k<=2000000 -> N.shiftl 1 k<=rear.
Proof.
 intros R K. eapply N.le_trans;[|exact (rear_low rear R)]. rewrite !N.shiftl_1_l. apply N.pow_le_mono_r;[discriminate|exact K].
Qed.
Lemma fits_cap rear : rear_ok rear -> (N.to_nat rear<=N.to_nat cap5)%nat.
Proof. intro R. pose proof (rear_high rear R) as H. revert H. generalize cap5. lia. Qed.
Global Opaque cap5.
