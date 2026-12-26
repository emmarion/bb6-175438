From L3 Require lin3e15_cross lin3e267_law lin3e35_hcr lin3e35_kap lin3e38_lvl lin3e38_sz lin3e39_inst lin3e9_inv lin3e9_unit.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e9_inv lin3e35_kap lin3e35_hcr lin3e38_sz lin3e38_lvl lin3e15_cross lin3e39_inst.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e267_law.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition shortDm ka h i :=
 Z.to_N ((-(4*target ka i+20)) mod 4^Z.of_nat (S (S h))).
Local Opaque PL AP cT target lin3b1_jump.LpN.
Theorem small_merge ka h i :
 (3<=ka)%nat -> (2*S h<=PbK ka)%nat -> (h<=PL ka 2)%nat ->
 let P:=PL ka (S (S i)) in let c:=residue ka h i in
 Z.to_N ((12*Z.of_nat P+16+4*c) mod 4^Z.of_nat (S (S h)))=shortDm ka h i.
Proof.
 intros K J H P c.
 destruct (small_residue ka h i K J H) as [w E]. fold P c in E.
 rewrite (lin3e38_sz.AP_R P (regPL ka _ K)) in E.
 pose proof (pow4_L P) as U.
 destruct (window_multiple ka h i K H) as [q D]. fold P in D. rewrite D in U.
 assert (M:4^Z.of_nat (S (S h))=4*mZ h).
 { unfold mZ. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. reflexivity. }
 unfold shortDm. rewrite M.
 replace (12*Z.of_nat P+16+4*c) with
    (-(4*target ka i+20)+(2*q-w)*(4*mZ h)).
 - rewrite Z_mod_plus_full. reflexivity.
 - replace ((2*q-w)*(4*mZ h)) with (8*(q*mZ h)-4*(w*mZ h)) by ring. lia.
Qed.
Theorem small_landing ka h i cl :
 (3<=ka)%nat -> (2*S h<=PbK ka)%nat -> (h<=PL ka 2)%nat ->
 let P:=PL ka (S (S i)) in let c:=residue ka h i in
 WokG (AP P) cl P h c = WokG (target ka i) cl P h 3.
Proof.
 intros K J H P c.
 destruct (small_residue ka h i K J H) as [w E]. fold P c in E.
 assert (R:c mod 4=3) by (unfold c,residue;rewrite mod_mZ_4;exact (cT_mod4 ka K _)).
 unfold WokG. rewrite R. change (3 mod 4) with 3.
 replace (AP P+uD cl-(c-3)) with (target ka i+uD cl-(3-3)+w*mZ h) by lia.
 rewrite Z_mod_plus_full. reflexivity.
Qed.
