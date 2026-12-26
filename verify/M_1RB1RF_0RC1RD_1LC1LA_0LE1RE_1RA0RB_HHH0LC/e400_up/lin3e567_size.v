From L3 Require lin3e27_geo lin3e39_inst lin3e508_dist lin3e510_size lin3e511_scale lin3e516_credit lin3e522_width lin3e538_size lin3e93_sweep.
From Coq Require Import Arith Lia NArith ZArith.
From L3 Require Import lin3e27_geo lin3e508_dist lin3e510_size lin3e511_scale lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e522_width lin3e516_credit lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e522_turn.stretched.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e229_hit.hitY.
From Coq Require Import Znumtheory.
From L3 Require Import lin3e538_size lin3e39_inst lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e252_amount.budget4 lin3e252_range.lift4 lam3 kap3K lin3e252_poly.weight4 lamT kapT.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Definition localSpan d := (16+8*d)%nat.
Definition walkWidth d b j := (width4 d b+300*j)%nat.
Definition walkScale d b j := muL (lamT 2)^Z.of_nat j*scaled4 d b.
Definition walkLow d b j := 64600+87*walkScale d b j.
Definition walkHigh d b j := 320000+30*walkScale d b j.
Lemma age_limit4 j :
 1<=muL (lamT 2)^Z.of_nat j<=p4 (300*j).
Proof.
 assert (A:1<=muL (lamT 2)<=p4 300) by (vm_compute;split;discriminate).
 induction j as [|j IH].
 - change (1<=1<=1). lia.
 - rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
   replace (300*S j)%nat with (300+300*j)%nat by lia. rewrite quad_plus.
   split;nia.
Qed.
Lemma walk_size d b j :
 1<=walkScale d b j /\ 65536*walkScale d b j<=p4 (walkWidth d b j).
Proof.
 destruct (scale_bound4 d b) as [L U]. destruct (age_limit4 j) as [A B].
 unfold walkWidth,walkScale. rewrite quad_plus.
 split;[nia|]. replace (65536*(muL (lamT 2)^Z.of_nat j*scaled4 d b)) with
   (65536*scaled4 d b*muL (lamT 2)^Z.of_nat j) by ring.
 apply Z.mul_le_mono_nonneg;lia.
Qed.
Lemma walk_shape d b j :
 (15|walkScale d b j) /\ (p4 (localSpan d)|walkScale d b j).
Proof.
 destruct (factors4 d b) as [A [v F]]. unfold walkScale. split;apply Z.divide_mul_r;[exact A|].
 replace (spanT d) with (localSpan d+4)%nat in F by (unfold spanT,localSpan;lia).
 rewrite quad_plus in F. exists (v*p4 4). rewrite F. ring.
Qed.
Lemma walk_room d b j :
 (8<=d /\ b<=d /\ 4*j<=d)%nat ->
 240*Z.of_nat (walkWidth d b j)<=p4 (localSpan d).
Proof.
 intro B. set (t:=localSpan d). pose proof (room_t (t-3) ltac:(unfold t,localSpan;lia)).
 replace t with (S (S (S (t-3)))) at 1 by (unfold t,localSpan;lia).
 rewrite !quad_step. unfold walkWidth,width4,ageWidth,reach_width,widthR,t,spanT,localSpan in *. lia.
Qed.
