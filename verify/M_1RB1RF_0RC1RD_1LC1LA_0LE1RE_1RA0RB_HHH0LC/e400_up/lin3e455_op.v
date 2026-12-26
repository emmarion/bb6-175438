From L3 Require lin3e0_fastphi.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b1_jump lin3e51_sweepv lin3e17_val.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e453_spec lin3d25_train lin3e83_law lin3e332_fast lin3e51_vseg lin3e123_tg lin3e123_chk.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition lastA ka g := OA (dtsN (S (PK ka))) (N.of_nat g).
Lemma as_A ka g r : last_side ka g r=objsV [lastA ka g] r.
Proof.
 unfold last_side,lastA. rewrite dts_train by (unfold PK;lia).
 cbn [objsV dtsN map trainR]. rewrite lin3e0_fastphi.LpF_eq,LpN_eq,Nat2N.id.
 replace (N.to_nat (6*N.of_nat (Lp (PK ka)))) with (6*Lp (PK ka)) by lia. reflexivity.
Qed.
Lemma gap6_class : gapb (Z.to_N ((14-quick 6 7844 2)/3)) 1 125601 125602=true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma class_at ka g p : S (PK ka)=N.to_nat p ->
 gapb (N.of_nat g) 1 125601 125602=true ->
 inOB (lastA ka g) (toOb (OAb [DBt 0 p] 1 125601 125602)).
Proof.
 intros E D. split;[|exact (gapb_ok _ _ _ _ D)].
 exists (@nil N). split;[|reflexivity]. rewrite dtsN_dseg,app_nil_r,E. reflexivity.
Qed.
Lemma gap_at ka i g : (3*Z.of_nat g=14-tokJ ka i 2)%Z ->
 N.of_nat g = Z.to_N ((14-quick ka i 2)/3).
Proof.
 intro H. rewrite quick_eq,<-H,Z.mul_comm,Z.div_mul by lia. apply N2Z.inj. rewrite nat_N_Z,Z2N.id by lia. reflexivity.
Qed.
Local Opaque gapb quick tokJ.
Lemma actual_class g : (3*Z.of_nat g=14-tokJ 6 7844 2)%Z ->
 inOB (lastA 6 g) (toOb (OAb [DBt 0 62801] 1 125601 125602)).
Proof.
 intro H. apply class_at.
 - vm_compute. reflexivity.
 - rewrite (gap_at 6 7844 g H). exact gap6_class.
Qed.
