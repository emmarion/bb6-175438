From Coq Require Import ZArith Arith Lia List.
From L3 Require Import lin3e27_geo lin3e39_inst lin3e41_fin lin3e40_w4 lin3e508_dist lin3e555_order lin3e579_speed lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lamT p4.
Definition squareAt i := (speed i * speed i)%nat.
Lemma square_step i : squareAt (S i)=(4*squareAt i)%nat.
Proof.
 unfold squareAt,speed. rewrite Nat.pow_succ_r by lia. ring.
Qed.
Lemma quad_times n m : p4 (n*m)=p4 m^Z.of_nat n.
Proof.
 induction n as [|n IH];[reflexivity|].
 rewrite Nat.mul_succ_l,quad_plus,IH,Nat2Z.inj_succ,Z.pow_succ_r by lia. ring.
Qed.
Theorem square_scale i : 4*lamT i<=p4 (squareAt i).
Proof.
 induction i as [|i IH];[vm_compute;discriminate|].
 rewrite square_step,quad_times,lamT_S.
 pose proof (lamT_ge i).
 change (4*lamNext (lamT i)<=p4 (squareAt i)^4).
 transitivity ((4*lamT i)^4);[|apply Z.pow_le_mono_l;lia].
 replace (4*lamNext (lamT i)) with ((2*lamT i*muL (lamT i))^2) by (unfold lamNext;ring).
 replace ((4*lamT i)^4) with ((16*lamT i*lamT i)^2) by ring.
 apply Z.pow_le_mono_l. unfold muL. nia.
Qed.
Lemma square_gain i u j : (j<=u)%nat ->
 1<=gainAt (lamT i) u j<=p4 (u*squareAt i).
Proof.
 intro J. pose proof (square_scale i). pose proof (lamT_ge i).
 set (l:=lamT i) in *. set (b:=p4 (squareAt i)) in *.
 unfold gainAt. rewrite quad_times. fold b.
 assert (L:1<=muL l<=b) by (unfold muL;lia).
 split.
 - enough (0<muL l^Z.of_nat j*l^Z.of_nat (u-j)) by lia.
   apply Z.mul_pos_pos;apply Z.pow_pos_nonneg;lia.
 - replace (Z.of_nat u) with (Z.of_nat j+Z.of_nat (u-j)) by lia.
   rewrite Z.pow_add_r by lia. apply Z.mul_le_mono_nonneg;
    first [apply Z.pow_nonneg;lia|apply Z.pow_le_mono_l;lia].
Qed.
