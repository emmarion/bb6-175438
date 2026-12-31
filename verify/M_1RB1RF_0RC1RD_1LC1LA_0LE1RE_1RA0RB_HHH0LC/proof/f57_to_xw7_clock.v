(* 3 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From L3 Require lin3e516_digit lin3e9_inv.
From L3 Require Import d0_to_e18_cycle e311_to_e525_entry e318_to_i23_rows e35_to_e702_origin e37_to_e127_toti e38_to_e239_charge e39_to_w48_pow
 e495_to_e498_short.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3f62_scale.
Lemma line_pow k : (4<=k)%nat -> 64*Z.of_nat k<=4^Z.of_nat k.
Proof. intro K. induction K as [|k K IH];[vm_compute;discriminate|]. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia. Qed.
End lin3f62_scale.

Module lin3i43_lean.
Import lin3e20_zone lin3e35_hcr lin3e38_k2 lin3e38_lvl lin3e39_inst.
Theorem size_at k i : (3<=k)%nat -> 3*Z.of_nat (PL k i)+8=4^Z.of_nat i*(46*4^Z.of_nat k-8).
Proof.
 intro K. induction i as [|i IH].
 - pose proof (lin3e38_k2.P_u k ltac:(lia)) as Pu. change (PL k 0) with (lin3e35_kap.PK k). change (4^Z.of_nat 0) with 1. lia.
 - change (PL k (S i)) with (lin3e20_zone.Pnx (PL k i)). unfold lin3e20_zone.Pnx. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia.
Qed.
Theorem size_top k i : (3<=k)%nat -> Z.of_nat (PL k i)<=2^(2*(Z.of_nat k+Z.of_nat i)+4).
Proof.
 intro K. pose proof (size_at k i K) as E. rewrite Z.pow_add_r,Z.pow_mul_r by lia. change (2^2) with 4. change (2^4) with 16. rewrite Z.pow_add_r by lia.
 pose proof (Z.pow_pos_nonneg 4 (Z.of_nat k) ltac:(lia) ltac:(lia)). pose proof (Z.pow_pos_nonneg 4 (Z.of_nat i) ltac:(lia) ltac:(lia)).
 replace (4^Z.of_nat i*(46*4^Z.of_nat k-8)) with (46*(4^Z.of_nat k*4^Z.of_nat i)-8*4^Z.of_nat i) in E by ring.
 assert (0<=4^Z.of_nat k*4^Z.of_nat i) by (apply Z.mul_nonneg_nonneg;(clear - H H0;lia)). lia.
Qed.
(* The same small price controls clearance and the two exceptional
   fee bands. It grows by a factor of ten, while P grows by four. *)
Theorem price_cone k i : (4<=k)%nat ->
  let p := Z.of_nat (PL k (S i)) in
  19*p <= -3*cT k i <= p*p /\ 1000 <= p.
Proof.
  intro K. induction i as [|i IH]; intro p.
  - pose proof (size_at k 1 ltac:(lia)) as E. change (4^Z.of_nat 1) with 4 in E. fold p in E.
    cbn [cT]. unfold c2z. pose proof (lK_Z k ltac:(lia)) as L. set (u := 4^Z.of_nat k) in *.
    assert (U : 256 <= u) by (unfold u; change 256 with (4^4); apply Z.pow_le_mono_r; lia).
    assert (G : 2000*p <= p*p) by (apply Z.mul_le_mono_nonneg_r; lia). lia.
  - cbv zeta in IH. cbn [cT].
    assert (E : p = 4*Z.of_nat (PL k (S i))+8).
    { unfold p. change (PL k (S (S i))) with (Pnx (PL k (S i))). unfold Pnx. lia. }
    rewrite E. lia.
Qed.
End lin3i43_lean.

Module lin3xw7_clock.
(* The date bound after a change of scale.
   Adding three to the date turns u -> 4*u+9 into multiplication by four.
   At depth i each elapsed step fixes 8*2^i digits. The same count pays
   for the toll test, the age of a row and its fee three dates earlier. *)
Import lin3e39_inst lin3e41_tow.
Local Open Scope nat_scope.
(* The date u comes after the last paid date of the entry i. *)
Definition dateOK k i u := lin3e641_seed.bound_age (k-3-i)<u.
Lemma date_low k i u : dateOK k i u -> i+4<=k -> 49<=u.
Proof.
 unfold dateOK. intros D I. replace (k-3-i) with (S (k-4-i)) in D by lia. cbn [lin3e641_seed.bound_age] in D.
 pose proof (lin3e641_seed.age_floor (k-4-i)). lia.
Qed.
Lemma elapsed k i u t : i+4<=k -> dateOK k i u -> u<=2*t+3 ->
 k+i+11<=2^i*t.
Proof.
 unfold dateOK. intros I D T. replace (k-3-i) with (S (k-4-i)) in D by lia. set (e:=k-4-i) in *.
 assert (Half:22*4^e<=t).
 { pose proof (lin3e641_seed.bound_exact (S e)) as E. rewrite Nat.pow_succ_r' in E.
   clear I. clearbody e. pose proof (Nat.pow_gt_lin_r 4 e ltac:(lia)). lia. }
 assert (N:i+e<2^i*4^e).
 { replace (4^e) with (2^(2*e)) by (rewrite Nat.pow_mul_r;reflexivity).
   rewrite <-Nat.pow_add_r. pose proof (Nat.pow_gt_lin_r 2 (i+2*e) ltac:(lia)). lia. }
 pose proof (Nat.mul_le_mono_l _ _ (2^i) Half). lia.
Qed.
Lemma age k i u a : i+4<=k -> a<=4*k+20 -> dateOK k i u -> S a<=lin3e579_speed.speed i*(u-u/2).
Proof.
 intros I A D. pose proof (Nat.Div0.mul_div_le u 2).
 pose proof (elapsed k i u (u-u/2) I D ltac:(lia)).
 unfold lin3e579_speed.speed. lia.
Qed.
Local Open Scope Z_scope.
(* The mass of a price is divisible by the growth of its u-j ordinary
   visits. So at depth i they settle the low 8*2^i*(u-j) digits.
   Both the root and the upper rows use this bound at any marker j. *)
Lemma price_digits d r k i u j a :
  (3<=k)%nat -> LvD d -> dlam d=lamT i -> dkap d=kapT k i ->
  (j<=u)%nat -> (2*a<=lin3e35_kap.PbK k)%nat -> (a<=8*2^i*(u-j))%nat ->
  (4^Z.of_nat a | lin3e573_order.valueAt d r u j - cT k i).
Proof.
 intros K D L E J B G. destruct a as [|h];[rewrite Z.pow_0_r;apply Z.divide_1_l|].
 pose proof (proj1 (lin3e516_digit.centered k i h 1 (lin3e573_order.valueAt d r u j) 0 K B)) as C. cbv zeta in C.
 rewrite Z.mul_0_r,!Z.add_0_r,!Z.mul_1_l in C. apply C.
 rewrite <-L,<-E. change (lin3e9_inv.mZ h | lin3e573_order.capital d (lin3e573_order.valueAt d r u j)).
 rewrite (lin3e573_order.mass_mark d r u j D J). unfold lin3e555_order.gainAt. rewrite L.
 apply Z.divide_mul_l,Z.divide_mul_r,lin3e579_speed.scale_age. exact G.
Qed.
End lin3xw7_clock.
