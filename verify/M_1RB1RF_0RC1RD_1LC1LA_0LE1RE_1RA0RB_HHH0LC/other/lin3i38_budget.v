From L3 Require lin3e27_geo lin3e35_kap lin3e83_law lin3h92_meter.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo lin3e35_kap lin3e83_law.
Local Open Scope Z_scope.
Local Opaque P0K lin3e137_cnt.cntA.
Local Transparent pK.
Local Notation turnsOKL := lin3h92_meter.turnsOKL.
Lemma meter_pos k : 1<=Yq k 17 4.
Proof.
 unfold Yq,cqK,uK. rewrite !p2_pow.
 change (Z.of_nat (4-2)) with 2. change (4*Z.of_nat 17-6-8*2) with 46.
 pose proof (Z.pow_pos_nonneg 4 (Z.of_nat k) ltac:(lia) ltac:(lia)).
 assert (1<=1021^2*2^46) by (vm_compute;discriminate). nia.
Qed.
Lemma charge_lateL k q : turnsOKL k q=true -> (35*(q+2)<P0K k)%nat.
Proof.
 unfold lin3h92_meter.turnsOKL,lin3h92_meter.chargeL,lin3h92_meter.measuredL,pK. rewrite Z.ltb_lt. intro H.
 pose proof (meter_pos k) as U.
 assert (L:2^35<=lam2) by (unfold lam2;lia).
 assert (V:2^(35*Z.of_nat (q+2))<=lam2^Z.of_nat (q+2)).
 { rewrite (Z.pow_mul_r 2 35) by lia. apply Z.pow_le_mono_l. lia. }
 assert (W:2^(35*Z.of_nat (q+2))<2^Z.of_nat (P0K k)).
 { refine (Z.le_lt_trans _ _ _ _ H).
   pose proof (Z.pow_pos_nonneg 2 (35*Z.of_nat (q+2)) ltac:(lia) ltac:(lia)) as Py.
   set (x:=lam2^Z.of_nat (q+2)) in *. clearbody x.
   set (y:=2^(35*Z.of_nat (q+2))) in *. clearbody y. set (Y:=Yq k 17 4) in *. clearbody Y. clear - U V Py.
   assert (X1:x<=Y*x) by nia. lia. }
 apply Z.pow_lt_mono_r_iff in W;lia.
Qed.
Local Opaque pK.
