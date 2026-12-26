From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e27_geo.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e236_deposit.
Import ListNotations.
From L3 Require Import lin3e39_inst lin3e39_sz lin3e38_lvl lin3e252_link lin3e252_amount lin3e252_poly lin3e42_fast lin3e38_sz lin3e252_formula lin3e40_w4 lin3e15_ucls lin3e39_ncfz lin3e252_bounds.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition tiny4 ka u :=
 0<=u /\ 1<=kap3K ka /\ 2^1100*vL lam3 (kap3K ka) u<=4^Z.of_nat (front3 ka).
Definition lift4 a :=
 2709673097206798899220538784929814407008381903081278913247881440099645351455548920460900617946216529072116159396926046449121614165442573+slope4 a*weight4.
Lemma linear_shift4 a p u k :
 amount4 a p u k=(18*p+17-64*a)+10*u+lift4 a*vL lam3 k u.
Proof.
 unfold amount4,lift4,linear4,vL. rewrite lam3_num. generalize (slope4 a). intro s. ring.
Qed.
Lemma fourth_shift ka u : (3<=ka)%nat ->
 let P:=front3 ka in let a:=4^Z.of_nat P in
 budget4 ka u=4+CONL P+10*u+lift4 a*vL lam3 (kap3K ka) u.
Proof.
 intros K P a. unfold a,P. rewrite (budget4_eq ka u K), linear_shift4, (cost_const4 ka K).
 reflexivity.
Qed.
Lemma fourth_factor ka u : (3<=ka)%nat ->
 let a:=4^Z.of_nat (front3 ka) in
 vL (lamT 2) (kapT ka 2) (budget4 ka u)=
 weight4*(10+(lam3-1)*lift4 a)*vL lam3 (kap3K ka) u.
Proof.
 intros K a. set (P:=front3 ka) in *.
 unfold vL at 1. rewrite Z.add_comm,kap4_eq,lam4_eq,kapLv_form.
 rewrite (fourth_shift ka u K). fold (front3 ka) P a.
 generalize (CONL P),(kap3K ka),(lift4 a). intros C k L.
 unfold vL,weight4,muL. rewrite lam3_num. ring.
Qed.
Lemma fourth_range ka u : (3<=ka)%nat -> tiny4 ka u ->
 lo4K ka<=budget4 ka u<=M4K ka /\ 0<=vL (lamT 2) (kapT ka 2) (budget4 ka u).
Proof.
 intros K (U & J & V). set (P:=front3 ka) in *.
 pose proof (proj1 (regA_PL ka 2 K)) as R. change (RegSz (front3 ka)) in R. fold P in R.
 pose proof (A_big _ R) as A. pose proof (n_A _ R) as D.
 pose proof (amount4_bounds _ (Z.of_nat P) _ _ A ltac:(lia) ltac:(lia) U J V) as E.
 split.
 - rewrite (budget4_eq _ _ K). fold P.
   assert (Y:4^Z.of_nat (Pnx P)=65536*(4^Z.of_nat P)^4).
   { unfold Pnx. replace (Z.of_nat (4*P+8)) with (8+Z.of_nat P*4) by lia.
     rewrite Z.pow_add_r,Z.pow_mul_r by lia. reflexivity. }
   unfold lo4K,M4K,RloG. change (PL ka 3) with (Pnx P).
   change (ub ucb3) with 3%N. rewrite Y.
   unfold Pnx. cbv zeta in E. split;[lia|apply Z.div_le_lower_bound;lia].
 - rewrite (fourth_factor ka u K). fold P.
   pose proof (slope4_bounds _ A) as S0a. unfold lift4.
   assert (G:0<=slope4 (4^Z.of_nat P)*weight4) by (eapply Z.le_trans;[|exact (proj1 S0a)];apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]).
   apply Z.mul_nonneg_nonneg;unfold weight4,vL in *;rewrite lam3_num in *;lia.
Qed.
