(* 12 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require String.
From L3 Require Import c4_to_e30_gen d0_to_e18_cycle e0_to_e0_fastphi e15_to_e17_bval e210_to_e690_price e21_to_e196_balance e221_to_e308_gate
 e225_to_e226_exit e27_to_e38_up e28_to_e28_merge e35_to_e702_origin e39_to_e311_floor e39_to_w48_pow e481_to_xu7_next e56_to_e84_odd e63_to_e72_lev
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
Definition lands d u g :=
 let P:=dP d in let x:=hitValue P u (Z.of_N g) in let E:=(2*S P+2)%nat in
 0<=x /\ 2*x<=5*4^Z.of_nat E /\
 winC E (dkc d) (djc d) (dkk d) (Z.to_N x mod 4^N.of_nat (S (djc d)))=true.
Definition enough d u g gf :=
 let P:=dP d in
 lands d u g /\ 0<=thirdGap P gf /\
 2<=token P u g /\ B0of P (dM d)<=token P u g-2.
Definition scaleR d := scG (dlam d) (dkap d).
Definition outR d := exitR (dlam d) (dkap d).
End lin3e257_gate.

Module lin3e333_return.
Import lin3e35_kap lin3e0_fastphi lin3e42_fast lin3e83_law lin3e332_fast.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition powA n := p2 (2*Z.of_nat n).
Definition powB n := p2 (4*Z.of_nat n).
Lemma powA_eq n : powA n=4^Z.of_nat n.
Proof. unfold powA. rewrite p2_pow,Z.pow_mul_r by lia. reflexivity. Qed.
Lemma powB_eq n : powB n=16^Z.of_nat n.
Proof. unfold powB. rewrite p2_pow,Z.pow_mul_r by lia. reflexivity. Qed.
Definition fastL n := Z.of_N (LpF n).
Definition fastK n := 24*fastL n-9*Z.of_nat n-4.
Definition fastC n := -12*fastL n-3*Z.of_nat n-16.
Definition costC n := (8*powB (S n)-30*powA (S n)-8)/15.
Definition fastO n :=
 -32*(shift (fastK n+fastC n) (2*Z.of_nat n) - costC n)
 +2048*powA (2*S n-3)+12-4*Z.of_nat (2*S n+2)-8+
 (8*fastL n+11*Z.of_nat n+42).
Lemma fastK_eq n : fastK n=KRf n.
Proof. unfold fastK,fastL. rewrite LpF_eq. reflexivity. Qed.
Lemma fastO_eq n : fastO n=OGf n.
Proof.
 unfold fastO,fastC,fastL,costC. rewrite shift_ok. fold (powA n).
 rewrite !powA_eq,powB_eq,LpF_eq,fastK_eq.
 rewrite (Z.mul_comm (KRf n+_)). reflexivity.
Qed.
Definition fastR ka i j :=
 (fastK (PK ka)+6-quick ka i j)/3.
End lin3e333_return.

Module lin3e206_single.
Import lin3e35_kap lin3e94_trunc lin3e63_step lin3e36_res lin3e16_res lin3e21_res lin3e35_hcr lin3e36_resK lin3e72_ind lin3e76_res.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition single m Fb0 n Gx objs R cf :=
  let m0 := S m in let l := seqL m in
  let ka := (m0 + 2)%nat in let nn := (lin3e63_step.kOf l - i0K ka - 1)%nat in
  let na := nk (P0K ka) (dK ka) (G0K ka) nn in let Wa := Wk (P0K ka) (dK ka) (G0K ka) nn in
  (1 <= n)%nat /\ TrS ka nn n Gx objs R (resN (LOd m0 l Fb0) [(na, Wa)]) cf.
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
Lemma retain_single m b t g R c :
 Nat.even m=true -> 1<=t ->
 TrS (S m+2) (nnL m) t g [] R (last_left (S m+2) (nnL m) (Lres m b)) c ->
 single m b t g [] R c.
Proof. intros E B. unfold nnL,Lres. rewrite E. exact (fun H => conj B H). Qed.
Local Opaque Lres last_left nnL TrS.
End lin3e330_five.

Module lin3e335_money.
Import lin3e0_fastphi lin3e42_fast lin3e332_fast lin3e333_return.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition fastE p := fastO p-(8*fastL p+11*Z.of_nat p+42).
Definition scaled p x := shift (128*x) (2*Z.of_nat p).
Lemma fastE_eq p : fastE p=PEf p.
Proof. unfold fastE,fastL. rewrite fastO_eq,LpF_eq. unfold OGf,Lz. ring. Qed.
Lemma scaled_eq p x : scaled p x = 128*4^Z.of_nat p*x.
Proof. unfold scaled. rewrite shift_ok. fold (powA p). rewrite powA_eq. ring. Qed.
End lin3e335_money.

Module lin3e335_child.
Import lin3e35_kap lin3e92_inv lin3e42_fast lin3e332_fast lin3e333_return.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma fastR_eq ka i j : (3<=ka)%nat -> fastR ka i j = remT ka i j.
Proof.
 intro K. unfold fastR,remT. rewrite fastK_eq,quick_eq.
 rewrite (KRf_eq (PK ka) (regA_PL ka 0 K)). reflexivity.
Qed.
End lin3e335_child.

Module lin3e335_after.
Import lin3e212_merge lin3e20_zone lin3e35_kap lin3e220_merge lin3e42_fast lin3e333_return lin3e335_money lin3e335_child.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition fast_bill ka i j :=
 scaled (PK ka) (fastR ka i j)+fastE (PK ka)-psiE0f (PK ka).
Lemma fast_bill_eq ka i j : (3<=ka)%nat -> fast_bill ka i j=billM ka i j.
Proof.
 intro K. assert (A:RegA (PK ka)) by exact (regA_PL ka 0 K).
 unfold fast_bill,billM,lin3e212_merge.debit.
 rewrite scaled_eq,fastR_eq,fastE_eq,PEf_eq,psiE0f_eq by assumption.
 replace (PEof (PK ka)) with (2*S (PK ka)+2)%nat by (unfold PEof;lia). reflexivity.
Qed.
End lin3e335_after.

Module lin3e482_bill.
Import lin3e35_kap lin3e220_merge lin3e481_mod lin3e333_return lin3e42_fast lin3e335_money lin3e335_after lin3e93_sweep.
Local Open Scope Z_scope.
Lemma factor4 w q : (w<=q)%nat ->
 exists z, 4^Z.of_nat q=p4 w*z.
Proof.
 intro K. destruct (drop_term _ _ 1 K) as [z Z]. exists z.
 rewrite Z.mul_1_r,p4_eq in Z. assumption.
Qed.
Local Opaque Z.of_nat N.of_nat lin3e93_sweep.p4.
Lemma bill_part ka i j w :
 (3<=ka)%nat -> (w<=PK ka)%nat ->
 exists z,15*billM ka i j=90*Z.of_nat (PK ka)+104+p4 w*z.
Proof.
 intros K W. rewrite <-fast_bill_eq by exact K.
 unfold fast_bill. rewrite fastE_eq,scaled_eq. unfold PEf,psiE0f. rewrite cKf_eq.
 set (n:=PK ka) in *.
 destruct (factor4 w n W) as [u A].
 destruct (factor4 w (S n) ltac:(lia)) as [v B].
 destruct (factor4 w (2*S n-3) ltac:(unfold n,PK in *;lia)) as [r C].
 pose proof (lin3e17_law.cK_closed n) as F.
 replace (16^Z.of_nat (S n)) with (4^Z.of_nat (S n)*4^Z.of_nat (S n))
   in F by (rewrite <-Z.pow_mul_l;reflexivity).
 rewrite B in F. rewrite A,C.
 rewrite Nat2Z.inj_add,Nat2Z.inj_mul,Nat2Z.inj_succ.
 change (Z.of_nat 2) with 2.
 exists (15*(128*u*fastR ka i j - 32*u*(KRf n+Cwf n)+2048*r)
      +32*(8*p4 w*v*v-30*v)).
 ring_simplify. ring_simplify in F. lia.
Qed.
Local Transparent Z.of_nat N.of_nat lin3e93_sweep.p4.
End lin3e482_bill.
