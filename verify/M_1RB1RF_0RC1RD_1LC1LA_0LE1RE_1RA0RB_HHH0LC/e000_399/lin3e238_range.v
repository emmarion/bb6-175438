From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3e20_zone lin3e27_geo lin3e38_k2.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e223_place lin3e237_amount lin3e238_poly lin3e238_formula lin3e238_small lin3e238_bounds lin3e38_sz lin3e39_sz lin3e40_l3 lin3e38_lvl lin3e15_ucls lin3e15_inst.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition lift3 a :=
 20406767589488497980346791654850573+slope3 a*weight3.
Lemma linear_shift a p u k :
 amount3 a p u k=(18*p+17-64*a)+10*u+lift3 a*vL lam2 k u.
Proof.
 unfold amount3,lift3,linear3,vL,lam2. generalize (slope3 a). intro s. ring.
Qed.
Lemma triple_shift ka u : (3<=ka)%nat ->
 let P:=upperP ka in let a:=4^Z.of_nat P in
 budget3 ka u=4+CONL P+10*u+lift3 a*vL lam2 (kap2K ka) u.
Proof.
 intros K P a. unfold a,P. rewrite (budget_eq ka u K), linear_shift, (cost_const ka K).
 reflexivity.
Qed.
Lemma triple_factor ka u : (3<=ka)%nat ->
 let a:=4^Z.of_nat (upperP ka) in
 vL lam3 (kap3K ka) (budget3 ka u)=
 weight3*(10+(lam2-1)*lift3 a)*vL lam2 (kap2K ka) u.
Proof.
 intros K a. set (P:=upperP ka) in *.
 unfold vL at 1. rewrite Z.add_comm,kap3K_eq,lam3_eq,kapLv_form.
 rewrite (triple_shift ka u K). fold (upperP ka) P a.
 generalize (CONL P),(kap2K ka),(lift3 a). intros C k L.
 unfold vL,weight3,muL,lam2. ring.
Qed.
Lemma third_range ka u : (3<=ka)%nat -> tiny3 ka u ->
 lo3K ka<=budget3 ka u<=M3K ka /\ 0<=vL lam3 (kap3K ka) (budget3 ka u).
Proof.
 intros K (U & J & V). set (P:=upperP ka) in *.
 pose proof (regP2 _ K) as R. fold (upperP ka) in R. fold P in R.
 pose proof (A_big _ R) as A. pose proof (n_A _ R) as D.
 pose proof (amount_bounds _ (Z.of_nat P) _ _ A ltac:(lia) ltac:(lia) U J V) as E.
 split.
 - rewrite (budget_eq _ _ K). fold P.
   assert (Y:4^Z.of_nat (Pnx P)=65536*(4^Z.of_nat P)^4).
   { unfold Pnx. replace (Z.of_nat (4*P+8)) with (8+Z.of_nat P*4) by lia.
     rewrite Z.pow_add_r,Z.pow_mul_r by lia. reflexivity. }
   unfold lo3K,M3K,RloG. change (PL ka 2) with (Pnx P).
   change (ub (ucz3 lin3k_phi.pA)) with 3%N. rewrite Y.
   unfold Pnx. cbv zeta in E. split;[lia|apply Z.div_le_lower_bound;lia].
 - rewrite (triple_factor ka u K). fold P.
   pose proof (slope_bounds _ A) as S0a. unfold lift3.
   assert (G:0<=slope3 (4^Z.of_nat P)*weight3) by (eapply Z.le_trans;[|exact (proj1 S0a)];apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]).
   apply Z.mul_nonneg_nonneg;unfold weight3,vL,lam2 in *;lia.
Qed.
