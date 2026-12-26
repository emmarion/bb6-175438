From L3 Require lin3e267_law lin3e35_hcr lin3e584_row lin3e591_adjust lin3e591_hit lin3e591_orbit lin3e591_price lin3e93_sweep.
From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e267_law lin3e584_row lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3e39_inst.cT lin3e38_lvl.PL lin3e9_inv.mZ lin3e35_kap.P0K.
From L3 Require Import lin3e591_orbit lin3e591_price lin3e35_hcr lin3e591_hit lin3e591_adjust lin3e93_sweep.
Local Open Scope Z_scope.
Fixpoint constantPart i : Z :=
 match i with O=>6400 | S t=>10*constantPart t+600 end.
Definition basePart i := 32000*10^Z.of_nat i.
Definition lowTerm z f := constantPart (rowIndex z)+87*f.
Definition highTerm z f := basePart (rowIndex z)+30*f.
Theorem target_affine k i :
 (1<=k)%nat ->
 15*target k i=constantPart i+p4 k*basePart i.
Proof.
 intro K. induction i as [|i IH].
 - unfold basePart. rewrite p4_eq,(lK_Z k K). cbn [target constantPart]. change (10^Z.of_nat 0) with 1. ring.
 - unfold basePart in *. cbn [target constantPart].
   rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
   replace (15*(10*target k i+40)) with (10*(15*target k i)+600) by ring.
   rewrite IH. ring.
Qed.
Theorem corrected_affine k z u j :
 (1<=k)%nat ->
 let f:=markFactor z u j in
 15*corrected k z u j=lowTerm z f+p4 k*highTerm z f.
Proof.
 intro K. unfold corrected,lowTerm,highTerm,impulse. cbv zeta.
 rewrite Z.mul_add_distr_l,target_affine,delta_exact by exact K. ring.
Qed.
Theorem corrected_hit_affine k z u :
 (1<=k)%nat ->
 let f:=pairFactor z u in let i:=rowIndex z in
 15*correctedHit k z u=(5*constantPart i+285+87*f)+p4 k*(5*basePart i+30*f).
Proof.
 intro K. unfold correctedHit,lastShift,pairFactor. cbv zeta.
 assert (E:forall v:Z,15*(4*v)=4*(15*v)) by (intro;ring).
 rewrite !Z.mul_add_distr_l,E,!corrected_affine by exact K.
 unfold lowTerm,highTerm. ring.
Qed.
Lemma constant_unit i : exists w,constantPart i=1+3*w.
Proof.
 induction i as [|i [w E]];[exists 2133;reflexivity|].
 exists (203+10*w). cbn [constantPart]. rewrite E. ring.
Qed.
