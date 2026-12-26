From L3 Require lin3e579_speed lin3e584_row lin3e585_guard lin3e585_marks lin3e590_bound lin3e592_base lin3e592_gain lin3e592_size lin3e592_square.
From Coq Require Import ZArith Arith Lia List.
From L3 Require Import lin3e579_speed lin3e584_row.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e39_inst.lamT lin3e93_sweep.p4.
From L3 Require Import lin3e592_square lin3e592_gain lin3e592_size lin3e585_marks lin3e592_base lin3e585_guard lin3e590_bound.
Local Open Scope nat_scope.
Lemma speed_room z : 64+2*z<=speed (S (rowIndex z)).
Proof. rewrite row_speed. induction z as [|z IH];[reflexivity|]. rewrite Nat.pow_succ_r by lia. lia. Qed.
Lemma base_room z u : 2*rowIndex z+60<=lock z u.
Proof.
 unfold lock. rewrite Nat.mul_add_distr_l,Nat.mul_1_r.
 pose proof (speed_room z). unfold rowIndex in *. lia.
Qed.
Lemma mark_limit k z u j :
 j<=u/2 -> ~readyDigits k (rowIndex z) (u-j) -> lock z u<=k.
Proof.
 intros J H. unfold readyDigits in H. unfold lock.
 pose proof (speed_room z). pose proof (Nat.Div0.mul_div_le u 2).
 pose proof (Nat.mul_le_mono_l (u/2) (u-j) (speed (S (rowIndex z))) ltac:(lia)).
 rewrite Nat.mul_add_distr_l in H |- *. unfold rowIndex in *. lia.
Qed.
Lemma child_limit k z l :
 ~feeReady k (rowIndex z) l -> lock z (1+4*l)<=k.
Proof.
 intro H. unfold feeReady in H. unfold lock.
 replace ((1+4*l)/2) with (2*l) by (apply (Nat.div_unique _ _ _ 1);lia).
 pose proof (speed_room z). rewrite !Nat.mul_add_distr_l in H |- *.
 unfold rowIndex in *. lia.
Qed.
Definition extraWidth z u := envelope z u+2*rowIndex z+24.
Definition testWidth k z u := k+extraWidth z u-1.
Lemma extra_bounds z u :
 lock z u<=extraWidth z u /\ extraWidth z u<=8*(lock z u*lock z u).
Proof.
 unfold extraWidth,envelope,widthAt,area,squareAt.
 set (s:=speed (S (rowIndex z))) in *.
 assert (R:64+2*z<=s) by apply speed_room.
 assert (C:2*rowIndex z+26<=s) by (unfold rowIndex;lia).
 change (s*(u/2+1)<=(S (S u)+4)*(s*s)+2+2*rowIndex z+24 /\
  (S (S u)+4)*(s*s)+2+2*rowIndex z+24<=8*(s*(u/2+1)*(s*(u/2+1)))).
 pose proof (Nat.div_mod u 2 ltac:(lia)). pose proof (Nat.mod_upper_bound u 2 ltac:(lia)).
 assert (J:u+6<=7*((u/2+1)*(u/2+1))) by nia.
 pose proof (Nat.mul_le_mono_r _ _ (s*s) J).
 pose proof (Nat.mul_le_mono_r (u/2+1) (u+6) s ltac:(lia)).
 assert (B:(u+6)*s<=(u+6)*(s*s)) by (apply Nat.mul_le_mono_l;nia).
 assert (D:s<=s*s*((u/2+1)*(u/2+1))) by nia.
 nia.
Qed.
