From L3 Require lin3e116_abs lin3e140_dth lin3e140_gap lin3e196_train lin3e35_kap lin3e36_res lin3e456_fit lin3e456_mod lin3e82_step lin3e93_sweep lin3k_phi.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3e82_step.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e36_res lin3e116_abs lin3e140_dth lin3e140_gap lin3e196_train lin3e456_fit lin3e456_mod lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma need_res m b : exists y,needL m b=4*y.
Proof.
 unfold needL. destruct (Ew_4 (ZL m b)) as [x X].
 rewrite X,p4_eq,Nat2Z.inj_succ,Z.pow_succ_r by lia.
 exists (x+(1-Z.of_nat (hL m))*4^Z.of_nat (qS m)+2*Z.of_nat (Lp (qS m-1))+2). ring.
Qed.
Lemma branch_at m b :
 let ka:=(S m+2)%nat in
 Z.of_nat (P0K ka)=31399 -> Z.of_N (lK ka)=1365 -> kcK ka=219805 ->
 residue m b=1%nat.
Proof.
 intros ka P L K. destruct (last_res m P L K) as (v & E).
 destruct (need_res m b) as (y & Y).
 unfold residue,bres,sweptI,gd2L. cbv zeta in E |- *. rewrite E,Y.
 replace ((120*v+30)/30) with (4*v+1) by lia.
 set (t:=trv _ _). replace ((-(64*t+152-(4*v+1-4*y))) mod 4) with 1 by lia.
 reflexivity.
Qed.
Theorem branch6 b : residue 3 b=1%nat.
Proof. apply branch_at;vm_compute;reflexivity. Qed.
Local Open Scope nat_scope.
Local Opaque lin3e91_chain.Fb1R residue lin3e83_law.tokJ sweptC dead budget.
