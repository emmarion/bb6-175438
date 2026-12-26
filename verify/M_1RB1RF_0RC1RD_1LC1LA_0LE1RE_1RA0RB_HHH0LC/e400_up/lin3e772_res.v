From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3s7_blk lin3e9_unit lin3e15_psi lin3e17_val lin3e17_valb lin3e19_can lin3e22_climb lin3e27_merge.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e28_merge lin3e772_win.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma p4_NZ p : Z.of_N (p4 p)=4^Z.of_nat p.
Proof. rewrite N2Z.inj_pow,nat_N_Z. reflexivity. Qed.
Lemma window_sign ent p k0 jw d :
 let M:=4^Z.of_nat (S (S jw)) in
 mwin ent p k0 jw (Z.to_N (d mod M))=true ->
 (S (S jw)<=p)%nat /\ d mod M<>0.
Proof.
 intros M H. unfold mwin in H. cbv zeta in H.
 repeat match goal with H:(_ && _)%bool=true |- _ => apply Bool.andb_true_iff in H as [? ?] end.
 repeat match goal with H:Nat.leb _ _=true |- _ => apply Nat.leb_le in H end.
 split;[lia|]. intro E. rewrite E in *. discriminate.
Qed.
Theorem signed_win ent p k0 jw s n G d :
 let q:=S p in let hb:=(LpN q <? s)%N in
 let rho:=if hb then (s-LpN q-1)%N else (s-1)%N in
 let X:=4^Z.of_nat p in let M:=4^Z.of_nat (S (S jw)) in
 (1<=rho<LpN q)%N -> (6<=G)%N ->
 Ev (blkN q rho)-Z.of_N (G-2)=8*X-d ->
 4-8*X<d -> 15*d<=112*X ->
 mwin ent p k0 jw (Z.to_N (d mod M))=true ->
 exists PE rhoE nE,mergeB q s n G (dtsN p)=Some (PE,rhoE,nE).
Proof.
 intros q hb rho X M [R L] H E U B W.
 destruct (window_sign ent p k0 jw d W) as [A N0]. fold M in N0.
 assert (P:0<M) by (unfold M;apply Z.pow_pos_nonneg;lia).
 pose proof (Z.mod_pos_bound d M P) as Bound.
 assert (T:0<=8*X-d) by (pose proof (Z.pow_pos_nonneg 4 (Z.of_nat p) ltac:(lia) ltac:(lia));unfold X in *;lia).
 assert (Scale:X=4^Z.of_nat (p-S (S jw))*M).
 { unfold X,M. rewrite <-Z.pow_add_r by lia. f_equal;lia. }
 refine (slope_win ent p k0 jw s n G (Z.to_N (8*X-d)) (Z.to_N (d mod M)) R L H _ _ _ _ _ W).
 - rewrite Z2N.id by exact T. exact E.
 - apply N2Z.inj_le. rewrite !N2Z.inj_mul,p4_NZ,Z2N.id by exact T. fold X. lia.
 - apply N2Z.inj_lt. rewrite N2Z.inj_add,Z2N.id,p4_NZ by exact T.
   rewrite !Nat2Z.inj_succ,!Z.pow_succ_r by lia. fold X. lia.
 - apply N2Z.inj_lt. rewrite Z2N.id,p4_NZ by lia. exact (proj2 Bound).
 - apply N2Z.inj. rewrite N2Z.inj_mod by (pose proof (p4_pos (S (S jw)));lia).
   rewrite N2Z.inj_sub by (apply N2Z.inj_le;rewrite Z2N.id,p4_NZ by lia;fold M;lia).
   rewrite !p4_NZ,!Z2N.id by lia. fold M.
   replace (8*X-d) with (-d+(8*4^Z.of_nat (p-S (S jw)))*M) by (rewrite Scale;ring).
   rewrite Z.mod_add by lia. apply Z.mod_opp_l_nz;lia.
Qed.
Definition offset p hb K r :=
 2*4^Z.of_nat (S p)-(K+Cw (S p) hb)+Z.of_N (6*LpN p-6)+4*r.
Lemma hit_offset p s G K r :
 let q:=S p in let hb:=(LpN q <? s)%N in
 let rho:=if hb then (s-LpN q-1)%N else (s-1)%N in
 (1<=rho<LpN q)%N -> (6<=G)%N ->
 Z.of_N (bOf q s)+(6*Z.of_N (LpN p)-4-Z.of_N G)=K-4*r ->
 Ev (blkN q rho)-Z.of_N (G-2)=8*4^Z.of_nat p-offset p hb K r.
Proof.
 intros q hb rho [R L] H B.
 pose proof (entry_Ev q s (Z.of_N (bOf q s)) 0 R L ltac:(clear;lia)) as E.
 fold hb rho in E. rewrite E. unfold offset. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
 fold q. pose proof (LpN_pos p). lia.
Qed.
