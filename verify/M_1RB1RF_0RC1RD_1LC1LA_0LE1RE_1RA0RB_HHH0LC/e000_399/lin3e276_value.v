From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3m3_child lin3r13_psi lin3e9_unit lin3e16_child lin3e19_cert lin3e20_zone lin3e27_merge.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e237_value lin3e257_div.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma child_account P x g rho m ct s inc :
 let q:=S (Pnx P) in let E:=(2*S P+2)%nat in
 (4100<=g)%N ->
 3*Z.of_N rho+Z.of_N m+3=(128*4^Z.of_nat P+1)*x+OGc (S P) (KR P) true ->
 psi (FE E tE) rho=128*4^Z.of_nat P*x+PEc (S P) (KR P) true ->
 childChk (pc3 P) rho (g-4) ct=Some (q,s,4%nat,inc,debc (pc3 P)) ->
 (s<=2*LpN q)%N ->
 15*psi (FO q tE) s=price3 P x g /\
 Z.of_N (6+3*s+(inc+m))=token P x g.
Proof.
 intros q E H O M C T.
 destruct (child_value _ _ _ _ _ _ _ _ _ C T) as (_ & V & I).
 assert (A:E=S (pc3 P)) by (unfold E,pc3;lia).
 rewrite <-A in V,I. rewrite N2Z.inj_sub in V,I by lia.
 change (Z.of_N 4) with 4 in V,I. change (Z.of_nat 4) with 4 in V,I.
 rewrite M,Z.sub_diag,Z.mul_0_r,Z.sub_0_r in V.
 change (15*psi (FO q tE) s=price3 P x g) in V. split;[exact V|].
 pose proof (psiE_cells E rho) as Y. pose proof (psiO_cells q s) as Z0.
 rewrite M in Y. pose proof (proj1 (exact_fees P x g)) as B.
 unfold yield3 in B. lia.
Qed.
