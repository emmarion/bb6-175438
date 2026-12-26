From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e27_geo lin3e38_k2 lin3e39_link.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e237_affine lin3e237_amount lin3e238_range lin3e40_l3.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition shift3 ka n := Nat.iter n (scG lam3 (kap3K ka)).
Definition origin3 ka n := Nat.iter n (next3 ka).
Lemma budget_next ka u : (3<=ka)%nat ->
 budget3 ka (next3 ka u)=scG lam3 (kap3K ka) (budget3 ka u).
Proof.
 intro K. apply (proj2 (vL_aff lam3 lam3_ge _ _ _)).
 rewrite !triple_factor by exact K.
 unfold next3. rewrite vL_T4G,<-lam3_eq.
 rewrite !Z.mul_assoc,(Z.mul_comm _ lam3),Z.mul_assoc. reflexivity.
Qed.
Local Opaque budget3 next3 scG kap3K.
Lemma budget_shift ka n u : (3<=ka)%nat ->
 budget3 ka (origin3 ka n u)=shift3 ka n (budget3 ka u).
Proof.
 intro K. unfold origin3,shift3. induction n as [|n IH];[reflexivity|].
 change (budget3 ka (next3 ka (Nat.iter n (next3 ka) u)) =
   scG lam3 (kap3K ka) (Nat.iter n (scG lam3 (kap3K ka)) (budget3 ka u))).
 rewrite (budget_next _ _ K). exact (f_equal _ IH).
Qed.
Lemma scaled_origin ka n u :
 vL lam2 (kap2K ka) (origin3 ka n u)=lam3^Z.of_nat n*vL lam2 (kap2K ka) u.
Proof.
 unfold origin3. induction n as [|n IH].
 - rewrite Z.pow_0_r,Z.mul_1_l. reflexivity.
 - change (vL lam2 (kap2K ka) (T4G lam2 (kap2K ka) (Nat.iter n (next3 ka) u)) =
     lam3^Z.of_nat (S n)*vL lam2 (kap2K ka) u).
   rewrite vL_T4G,<-lam3_eq,IH,Nat2Z.inj_succ,Z.pow_succ_r by lia.
   rewrite Z.mul_assoc. reflexivity.
Qed.
Lemma scaled_pos ka n u : 0<=u -> 1<=kap2K ka -> 0<=origin3 ka n u.
Proof.
 intros U A. pose proof (scaled_origin ka n u) as E.
 assert (B:1<=lam3^Z.of_nat n) by (pose proof lam3_ge;pose proof (Z.pow_pos_nonneg lam3 (Z.of_nat n) ltac:(lia) ltac:(lia));lia).
 unfold vL,lam2 in E. nia.
Qed.
Lemma scale_price n : lam3^Z.of_nat n<=3^Z.of_nat (100*n).
Proof.
 rewrite Nat2Z.inj_mul,Z.pow_mul_r by lia.
 apply Z.pow_le_mono_l. split;[pose proof lam3_ge;lia|vm_compute;discriminate].
Qed.
