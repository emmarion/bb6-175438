From L3 Require lin3c1_entry lin3e0_fastphi.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e196_born lin3e225_resume lin3e108_end lin3e9_unit lin3e35_kap lin3e35_cst lin3s3_fdesc lin3e106_cons lin3e98_frz0 lin3c2_phi.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma birth_round p c : 1<=p -> birth_cost p c -> c=cQ (S p).
Proof.
 intros P C.
 pose proof (lin3c1_entry.Lp_ge5 p P) as L. unfold cQ. replace (S p-1) with p by lia.
 rewrite lin3e0_fastphi.LpF_eq,LpN_eq.
 replace (2*N.of_nat (Lp p)-1)%N with (N.of_nat (2*Lp p-1)) by lia.
 rewrite phiOF_eq. unfold phiO.
 replace (2*Lp p-1=?0) with false by (symmetry;apply Nat.eqb_neq;lia).
 replace (2*Lp p-1<=?Lp p) with false by (symmetry;apply Nat.leb_gt;lia).
 replace (2*Lp p-1-Lp p-1) with (Lp p-2) by lia.
 pose proof (lin3k_phi.bridge [0] (blk p (Lp p-2)) t1 ltac:(repeat constructor) (or_intror eq_refl)) as J.
 cbn [app] in J. rewrite J.
 unfold birth_cost,Vpl,WP in C. rewrite (WP_split p P) in C. cbn [dg pdig app] in C.
 change (1::0::dg (blk p (Lp p-2))++[0]) with ([1;0]++dg (blk p (Lp p-2))++[0]) in C.
 rewrite (dsweep_dig [1;0] _ tE ltac:(discriminate) ltac:(repeat constructor) (or_introl eq_refl)) in C.
 destruct (rnd (blk p (Lp p-2))) as [[v d] e]. inversion C. reflexivity.
Qed.
Theorem child_fee_exact p c : 1<=p -> birth_cost p c -> chargeChild p c=Z.of_nat (Nfz p).
Proof.
 intros P H. unfold chargeChild. rewrite (birth_round _ _ P H).
 pose proof (UKg_gen p P) as K. rewrite kap_kapG,LpN_eq in K. unfold UKg in K.
 pose proof (cQ_gen p P). pose proof (Nfz_kap p P). lia.
Qed.
