From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e35_kap lin3e137_cnt lin3e697_pair lin3e705_end lin3e705_gate lin3e706_shape lin3e708_row lin3e709_stock.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma stock_seven : stock 3 3484=1740.
Proof.
 pose proof (kL_closed 4) as C.
 change (3*(2*Z.of_nat (kL 4)+4+4-12)=46*4095)%Z in C.
 assert (E:cntA 4 false=2*tailPairs 3484+2*1740+1).
 { change (kL 4=2*tailPairs 3484+2*1740+1).
   assert (D:Z.of_nat (2*tailPairs 3484+2*1740+1)=31397%Z) by (vm_compute;reflexivity).
   apply Nat2Z.inj. rewrite D. lia. }
 unfold stock,turnsLeft. change (S 3) with 4. rewrite E,seven_left.
 generalize (tailPairs 3484). intro v.
 replace (2*v+2*1740+1-2*v-1) with (1740*2) by lia.
 apply Nat.div_mul. discriminate.
Qed.
Lemma size_formula p u t :
 (Z.of_nat p=125607)%Z -> (Z.of_nat u=1740)%Z -> (Z.of_nat t=6977)%Z ->
 Z.of_nat (2*p+2+7+u*(2*p+2+3)+t-4)=437379256%Z.
Proof.
 intros P U T. rewrite Nat2Z.inj_sub by lia. repeat rewrite Nat2Z.inj_add || rewrite Nat2Z.inj_mul.
 rewrite P,U,T. reflexivity.
Qed.
Theorem size_seven : Z.of_nat (sweepSize 3 3484)=437379256%Z.
Proof.
 unfold sweepSize,PK. rewrite stock_seven.
 apply size_formula;[exact scale_seven|reflexivity|vm_compute;reflexivity].
Qed.
