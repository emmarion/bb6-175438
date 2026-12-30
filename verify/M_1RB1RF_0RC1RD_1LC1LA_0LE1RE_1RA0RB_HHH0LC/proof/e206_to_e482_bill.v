(* 7 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require String.
From L3 Require Import c4_to_e30_gen d0_to_e18_cycle e0_to_e0_fastphi e15_to_e17_bval e210_to_e690_price e21_to_e196_balance e221_to_e308_gate
 e225_to_e226_exit e27_to_e38_up e28_to_e28_merge e35_to_e702_origin e39_to_e311_floor e39_to_w48_pow e56_to_e84_odd e63_to_e72_lev
 e74_to_e96_ind e83_to_e105_model e89_to_e701_range e9_to_e16_pi r2_to_r6_sym r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e236_deposit.
Import lin3e20_zone lin3e223_place.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition front3 ka:=Pnx (upperP ka).
End lin3e236_deposit.

Module lin3e237_value.
Import lin3t_round lin3b1_jump lin3r13_psi lin3e9_unit lin3e16_child lin3e16_turn lin3e27_merge lin3e27_law.
Local Open Scope Z_scope.
Definition pc3 (P:nat):=(2*P+3)%nat.
Definition odd3 P := (2*pc3 P+3)%nat.
Definition phi3 P s := psi (FO (odd3 P) tE) s.
Definition final3 P := Z.of_nat (lin3s3_fdesc.usedEndF (odd3 P) t1)+Z.of_nat (cQ (odd3 P)).
Definition price3 P x g :=
 CD P-30*FF (pc3 P)*(128*4^Z.of_nat P*x+PEc (S P) (KR P) true-(Z.of_N g-4)).
Definition yield3 P x g :=
 price3 P x g+
 15*((128*4^Z.of_nat P+1)*x+OGc (S P) (KR P) true-3-
     (128*4^Z.of_nat P*x+PEc (S P) (KR P) true)+(Z.of_N g-4))+
 5*(2*FF (pc3 P)+12*Z.of_nat (pc3 P)+55).
End lin3e237_value.

Module lin3e257_div.
Import lin3e9_unit lin3e27_merge lin3e237_value lin3e27_law lin3e16_child.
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
 replace (30*FF (pc3 P)*(128*4^Z.of_nat P*x+PEc (S P) (KR P) true-(Z.of_N g-4)))
    with (30*(FF (pc3 P)*(128*4^Z.of_nat P*x+PEc (S P) (KR P) true-(Z.of_N g-4)))) by ring.
 clear H G. generalize (FF (pc3 P)*(128*4^Z.of_nat P*x+PEc (S P) (KR P) true-(Z.of_N g-4))),
    ((128*4^Z.of_nat P+1)*x+OGc (S P) (KR P) true-3-
     (128*4^Z.of_nat P*x+PEc (S P) (KR P) true)+(Z.of_N g-4)),(phi3 P 0),(final3 P).
 intros. split;lia.
Qed.
End lin3e257_div.

Module lin3e257_gate.
Import lin3e41_tow lin3e39_link lin3e34_tr lin3e257_exit lin3e28_cert lin3e257_div lin3e229_hit lin3e230_cost.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition scaleR d := scG (dlam d) (dkap d).
Definition outR d := exitR (dlam d) (dkap d).
End lin3e257_gate.

Module lin3e206_single.
Import lin3e35_kap lin3e94_trunc lin3e63_step lin3e36_res lin3e16_res lin3e21_res lin3e35_hcr lin3e36_resK lin3e72_ind lin3e76_res.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition single m n Gx R cf :=
  let m0 := S m in let l := seqL m in
  let ka := (m0 + 2)%nat in let nn := (lin3e63_step.kOf l - i0K ka - 1)%nat in
  let na := nk (P0K ka) (dK ka) (G0K ka) nn in let Wa := Wk (P0K ka) (dK ka) (G0K ka) nn in
  (1 <= n)%nat /\ TrS ka nn n Gx R (resN (LOd m0 l) [(na, Wa)]) cf.
End lin3e206_single.

Module lin3e326_suffix.
Import lin3e35_kap lin3e36_res lin3e36_resK lin3e78_old lin3e16_res lin3e21_res lin3e35_hcr.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition last_left ka a l :=
 resN l [(nk (P0K ka) (dK ka) (G0K ka) a,Wk (P0K ka) (dK ka) (G0K ka) a)].
End lin3e326_suffix.

Module lin3e330_five.
Import String lin3e94_trunc lin3e326_suffix lin3e206_single lin3e96_ind.
Local Open Scope string_scope. Local Open Scope nat_scope.
Lemma retain_single m t g R c :
 Nat.even m=true -> 1<=t ->
 TrS (S m+2) (nnL m) t g R (last_left (S m+2) (nnL m) (Lres m)) c ->
 single m t g R c.
Proof. intros E B. unfold nnL,Lres. rewrite E. exact (fun H => conj B H). Qed.
Local Opaque Lres last_left TrS.
End lin3e330_five.
