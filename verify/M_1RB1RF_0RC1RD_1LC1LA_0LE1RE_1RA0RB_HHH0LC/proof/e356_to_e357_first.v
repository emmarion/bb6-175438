(* 2 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import c1_to_z09_cross d0_to_e12_ret e17_to_e19_step e19_to_e21_chk e26_to_e485_digits e354_to_e484_width e36_to_e78_old.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e356_size.
Import lin3k_phi lin3e13_turn lin3e21_pass lin3e21_res lin3e35_kap lin3e36_res lin3e78_old lin3b1_jump lin3e35_cst lin3e19_land lin3e19_can
 lin3e35_hcr lin3s7_blk lin3e106_width lin3e356_width.
Definition tokenN P d G i :=
 (3 + (3 * (s0N P - (valW (wk P d G i) + offO P (hOf P (Yk P d G i)))) + 2))%N.
Lemma chunk_length ka i :
 let P:=P0K ka in let d:=dK ka in let G:=GK ka 0 in
 N.of_nat (lsLen (packetK (lin3e78_old.chk ka i))) =
 (N.of_nat (lsLen (chK (Wk P d G i)))+2+tokenN P d G i)%N.
Proof.
 intros P d G. unfold packetK,lin3e78_old.chk. cbn [fst snd].
 rewrite lsLen_app. cbn [lsLen]. unfold nk,tokenN. unfold P,d,G. lia.
Qed.
Definition chunkN ka i :=
 let P:=P0K ka in let d:=dK ka in let G:=GK ka 0 in
 (N.of_nat (lsLen (chK (Wk P d G i)))+2+tokenN P d G i)%N.
Lemma pair_size ka i :
 Z.of_nat (pair_width ka i)=Z.of_N (chunkN ka i+chunkN ka (S i)).
Proof.
 unfold pair_width. rewrite <-nat_N_Z,Nat2N.inj_add,!chunk_length. reflexivity.
Qed.
(* the value from the base-four number of the word, linear in its length *)
Import lin3c7_cross.
Fixpoint dig (a:N) (w:list ps) : N :=
 match w with [] => a | x::v => dig (match x with pD|pDp => N.double (N.double a) | pC => N.succ_double (N.double a)
  | pB|pBp => N.double (N.succ_double a) | pA => N.succ_double (N.succ_double a) end) v end.
Fixpoint rest (w:list ps) : N :=
 match w with [] => 0%N | x::v => (match x with pDp => 0 | pD => 3 | pC => 2 | pBp => 1 | pB => 4 | pA => 3 end+rest v)%N end.
Lemma dig_eq w : forall a, (4*dig a w+rest w=a*(3*LpN (length w)+1)+3*valW w)%N.
Proof.
 induction w as [|x v IH];intro a;[cbn [dig rest valW length LpN];lia|]. cbn [dig rest valW length]. specialize (IH (match x with pD|pDp => N.double (N.double a)
  | pC => N.succ_double (N.double a) | pB|pBp => N.double (N.succ_double a) | pA => N.succ_double (N.succ_double a) end)).
 rewrite LpN_S. revert IH. generalize (LpN (length v)),(valW v),(rest v).
 destruct x;cbn [offp];rewrite ?N.succ_double_spec,?N.double_spec,?N.succ_double_spec,?N.double_spec;intros;lia.
Qed.
Lemma val_dig w : valW w=((4*dig 0 w+rest w)/3)%N.
Proof. rewrite dig_eq,N.mul_0_l,N.add_0_l,N.mul_comm,N.div_mul by discriminate. reflexivity. Qed.
Lemma hOf_shift M e : lin3e19_can.hOf M e=(1-N.shiftr e (N.of_nat (2*S M)))%N.
Proof. unfold lin3e19_can.hOf. rewrite lin3e36_res.pow4_2,<-N.shiftr_div_pow2. reflexivity. Qed.
Lemma width_five : (Z.of_nat (pair_width 5 3) mod 4=0)%Z.
Proof. rewrite pair_size. unfold chunkN,tokenN,Wk,wk,hk,Yk,Cn.
 rewrite (Cz_K 5 ltac:(lia)),!val_dig,!hOf_shift,<-!lowWL_eq.
 (match goal with |- @eq _ _ ?y => vm_cast_no_check (eq_refl y) | |- Z.lt _ _ => vm_cast_no_check (eq_refl Lt) end). Qed.
End lin3e356_size.

Module lin3e357_first.
Import lin3e21_res lin3e356_width lin3c7_cross lin3e35_cst lin3e356_size.
Lemma first_width : (Z.of_nat (pair_width 5 1) mod 4=0)%Z.
Proof. rewrite pair_size. unfold chunkN,tokenN,Wk,wk,hk,Yk,Cn.
 rewrite (Cz_K 5 ltac:(lia)),!val_dig,!hOf_shift,<-!lowWL_eq.
 (match goal with |- @eq _ _ ?y => vm_cast_no_check (eq_refl y) | |- Z.lt _ _ => vm_cast_no_check (eq_refl Lt) end). Qed.
End lin3e357_first.
