From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3e13_turn lin3e21_pass lin3e21_res lin3e35_kap lin3e36_res lin3e78_old lin3b1_jump lin3e35_cst.
Import ListNotations.
From L3 Require Import lin3e19_land lin3e19_can lin3e35_hcr lin3s7_blk lin3e106_width lin3e356_width.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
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
From L3 Require Import lin3c7_cross lin3e35_cst lin3s7_blk.
Local Open Scope nat_scope.
Fixpoint with_scale (w:list ps) : N*N :=
 match w with
 | [] => (1%N,0%N)
 | x::v => let '(p,z):=with_scale v in ((4*p+1)%N,(offp x p+z)%N)
 end.
Lemma with_scale_eq w : with_scale w=(LpN (length w),valW w).
Proof.
 induction w as [|x w IH];[reflexivity|]. cbn [with_scale]. rewrite IH. reflexivity.
Qed.
Lemma val_fast w : valW w=snd (with_scale w).
Proof. rewrite with_scale_eq. reflexivity. Qed.
Lemma width_five : (Z.of_nat (pair_width 5 3) mod 4=0)%Z.
Proof. rewrite pair_size. unfold chunkN,tokenN,Wk,wk,hk,Yk,Cn.
 rewrite (Cz_K 5 ltac:(lia)),!val_fast,<-!lowWL_eq.
 (match goal with |- @eq _ _ ?y => vm_cast_no_check (eq_refl y) | |- Z.lt _ _ => vm_cast_no_check (eq_refl Lt) end). Qed.
