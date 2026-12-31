(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require lin3e94_trunc.
From L3 Require Import d0_to_e18_cycle e27_to_e38_up e9_to_e16_pi r2_to_r6_sym r_to_t_count.
Unset Lia Cache. Unset Nia Cache.

Module lin3e237_value.
Import lin3t_round lin3b1_jump lin3r13_psi lin3e9_unit lin3e16_child lin3e27_merge lin3e27_law.
Local Open Scope Z_scope.
Definition pc3 (P:nat):=(2*P+3)%nat.
Definition odd3 P := (2*pc3 P+3)%nat.
Definition phi3 P s := psi (FO (odd3 P) tE) s.
Definition final3 P := Z.of_nat (cQ (odd3 P)).
Definition price3 P x g :=
 CD P-30*FF (pc3 P)*(128*4^Z.of_nat P*x+PEc (S P) (KR P)-(Z.of_N g-4)).
Definition yield3 P x g :=
 price3 P x g+
 15*((128*4^Z.of_nat P+1)*x+OGc (S P) (KR P)-3-
     (128*4^Z.of_nat P*x+PEc (S P) (KR P))+(Z.of_N g-4))+
 5*(2*FF (pc3 P)+12*Z.of_nat (pc3 P)+55).
End lin3e237_value.

Module lin3e257_div.
Import lin3e237_value lin3e27_law lin3e16_child.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma fourth_power n : exists a, 4^(2*Z.of_nat n)=15*a+1.
Proof.
 induction n as [|n [a E]].
 - exists 0. reflexivity.
 - exists (16*a+1). rewrite Nat2Z.inj_succ.
   replace (2*Z.succ (Z.of_nat n)) with (2*Z.of_nat n+2) by lia.
   rewrite Z.pow_add_r,E by lia. ring.
Qed.
Lemma ff_residue P : exists a, FF (pc3 P)=15*a+4.
Proof.
 destruct (fourth_power (P+2)%nat) as [a E]. exists (4*a).
 unfold FF,pc3. replace (Z.of_nat (2*P+3+2)) with (2*Z.of_nat (P+2)+1) by lia.
 rewrite Z.pow_add_r,E by lia. ring.
Qed.
Lemma divisors P : exists b c,
 CD P=15*b /\ 5*(2*FF (pc3 P)+12*Z.of_nat (pc3 P)+55)=15*c.
Proof.
 destruct (ff_residue P) as [a H].
 unfold CD. change (2*P+3)%nat with (pc3 P). rewrite H.
 exists (330*a*a+176*a+15-8*(Z.of_nat (pc3 P)+3)*(15*a+5)).
 exists (10*a+4*Z.of_nat (pc3 P)+21). split;ring.
Qed.
Definition bill P x g := price3 P x g-15*phi3 P 0+15*final3 P.
Definition token P x g := 6+yield3 P x g/15.
Theorem exact_fees P x g :
 15*(token P x g-6)=yield3 P x g /\ 15*(bill P x g/15)=bill P x g.
Proof.
 destruct (divisors P) as (b & c & H & G).
 unfold token,bill,yield3,price3. rewrite H,G.
 intros. split;lia.
Qed.
End lin3e257_div.
