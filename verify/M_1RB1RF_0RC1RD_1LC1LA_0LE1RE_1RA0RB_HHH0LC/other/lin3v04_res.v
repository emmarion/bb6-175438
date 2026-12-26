From L3 Require Import lin3e17_law.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3e9_unit.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR.
From L3 Require Import lin3e774_residue lin3e775_bill lin3e775_walk lin3e17_law.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
Lemma qK_res p : exists c, Z.of_N (qK p)=4*c+2*Z.of_nat p.
Proof.
 induction p as [|p [c IH]];[exists 0;reflexivity|].
 pose proof (LpN_Z (S p)) as EL.
 rewrite !Nat2Z.inj_succ,!Z.pow_succ_r in EL by lia.
 cbn [qK]. rewrite N2Z.inj_add,N2Z.inj_mul,IH. change (Z.of_N 6) with 6.
 set (L:=Z.of_N (LpN (S p))) in *. set (a:=4^Z.of_nat p) in *.
 exists (c+(L-1)/4*6+1).
 assert (E:L=4*((L-1)/4)+1).
 { pose proof (Z.div_mod (L-1) 4 ltac:(lia)). pose proof (Z.mod_pos_bound (L-1) 4 ltac:(lia)). lia. }
 lia.
Qed.
Theorem short_token_res n T : (1<=n)%nat -> T mod 4=0 -> shortToken n n T mod 4=2.
Proof.
 intros N1 HT. unfold shortToken,shortE,evenValue. change (hdd true) with O.
 destruct (qK_res (n-1)) as [c ->].
 set (s:=scale (n+n-2)). set (v:=afterValue n (T+scale (S n))).
 pose proof (Z.div_mod T 4 ltac:(lia)) as DT. rewrite HT in DT.
 replace (2048*s*(Z.of_nat 0+1)+12-32*v+(4*c+2*Z.of_nat (n-1))-T-2*Z.of_nat n+10+2*Z.of_nat (n+n+3))
   with (2+4*(512*s-8*v+c+Z.of_nat n-T/4+6)) by lia.
 set (y:=512*s-8*v+c+Z.of_nat n-T/4+6).
 replace (2+4*y) with (2+y*4) by lia. rewrite Z.mod_add by lia. reflexivity.
Qed.
