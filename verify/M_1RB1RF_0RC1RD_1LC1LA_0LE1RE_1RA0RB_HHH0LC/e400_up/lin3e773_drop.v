From BusyCoq Require Individual62.
From L3 Require lin3b1_jump lin3e0_fastphi lin3e16_turn lin3e20_asc lin3e212_edge lin3e35_hcr lin3e38_sz lin3e525_tick lin3e767_cross lin3e772_index lin3e9_inv lin3e9_unit lin3r19_jump lin3r_round lin3t_round.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3b1_jump lin3e9_unit lin3e9_inv lin3e20_asc lin3e38_sz lin3e525_tick.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR AP lin3e570_row.rowIn.
From L3 Require Import lin3t_round lin3e767_cross lin3e772_index lin3e35_hcr lin3e16_turn lin3r19_jump lin3e212_edge.
Local Open Scope Z_scope.
Definition usedTo P a j := usedFN (FO (S P) t1) a (a-j).
Lemma move_contact P a b G x j :
 contactData P x G a b -> (j<=a)%N -> (usedTo P a j+6<=G)%N ->
 contactData P x (G-usedTo P a j)%N j (3*(a-j)+b)%N.
Proof.
 intros (Ha & Hg & B & U) J H.
 pose proof (bOf_psi _ _ Ha) as Ba.
 pose proof (bOf_psi (S P) j ltac:(lia)) as Bj.
 pose proof (used_psi (FO (S P) t1) a (a-j) (or_intror eq_refl) Ha ltac:(lia)) as W.
 replace (a-(a-j))%N with j in W by lia. rewrite !psi_t1 in W.
 unfold usedTo in *. split;[lia|]. split;[lia|]. split;lia.
Qed.
Lemma move_cross P s n Y gs Bs a b G j :
 Crosses P s n Y gs Bs a b G -> (j<=a)%N -> (usedTo P a j<=G)%N ->
 Crosses P s n Y gs Bs j (3*(a-j)+b)%N (G-usedTo P a j)%N.
Proof.
 intros (Bt & Ha & Run) J H. split;[exact Bt|]. split;[lia|].
 intros l rr. eapply evstep_trans;[exact (Run l rr)|].
 destruct (phi_jump_N (FO (S P) t1) a (a-j) G (ls l (btoks Bs)) (N.to_nat b) rr
   (or_intror eq_refl) Ha ltac:(lia) H) as (t & _ & R).
 destruct (phiFN_O (S P) a) as [A B]. destruct (phiFN_O (S P) j) as [C D].
 replace (a-(a-j))%N with j in R by lia.
 replace (N.to_nat (3*(a-j)+b)) with (3*N.to_nat (a-j)+N.to_nat b)%nat by lia.
 rewrite A,B,C,D in R. apply multistep_evstep_iff. exists t. exact R.
Qed.
Lemma drop_room P a x e :
 let L:=LpN (S P) in let X:=4^Z.of_nat P in
 RegSz P -> (L<a<=2*L)%N ->
 Z.of_N (bOf (S P) a)=KR P-4*x+4-Z.of_N e ->
 8*X+3*Z.of_nat P+12<=chargeAt P x ->
 (usedTo P a L+6<=sixGap P-e)%N.
Proof.
 intros L X R [J Ha] B H.
 pose proof (between _ _ _ _ R Ha B) as D. fold L in D.
 pose proof (used_psi (FO (S P) tE) (L+1) 1 (or_introl eq_refl)
   ltac:(change (L+1<=2*L)%N;lia) ltac:(lia)) as I.
 pose proof (single_limit (FO (S P) tE) (L+1) (or_introl eq_refl)
   ltac:(change (1<=L+1<=2*L)%N;lia)) as S0.
 pose proof (used_psi (FO (S P) t1) a (a-L) (or_intror eq_refl) Ha ltac:(lia)) as W.
 replace (L+1-1)%N with L in I by lia. replace (a-(a-L))%N with L in W by lia.
 rewrite !psi_t1 in W. unfold edgeAt in D. fold X in D.
 unfold sixGap,usedTo. rewrite lin3e0_fastphi.LpF_eq.
 pose proof (pow4_L P) as F. rewrite Nat2Z.inj_succ,Z.pow_succ_r in F by lia. fold X in F.
 lia.
Qed.
