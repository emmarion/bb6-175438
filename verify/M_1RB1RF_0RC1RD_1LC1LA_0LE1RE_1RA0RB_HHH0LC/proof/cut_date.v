(* How long after its cut a row has gone, and the low digits of its price that this fixes. *)
From Coq Require Import Arith List NArith ZArith Lia Znumtheory Zpow_facts.
From L3 Require root_turn row_gaps row_order size_costs size_level.
From L3 Require Import row_table row_visit size_regular register_size.

Module cut_price.
Import row_visit size_costs size_regular_level row_table.
Local Open Scope Z_scope.
Lemma line_pow k : (4<=k)%nat -> 64*Z.of_nat k<=p4 k.
Proof. intro K. induction K as [|k K IH];[vm_compute;discriminate|]. rewrite fourS. lia. Qed.
Theorem size_at k i : (3<=k)%nat -> 3*Z.of_nat (PL k i)+8=p4 i*(46*p4 k-8).
Proof.
 intro K. induction i as [|i IH].
 - pose proof (size_regular_level.P_u k ltac:(lia)) as Pu. change (PL k 0) with (size_level.PK k). change (p4 0) with 1. lia.
 - change (PL k (S i)) with (row_visit.Pnx (PL k i)). unfold row_visit.Pnx. rewrite fourS. lia.
Qed.
Theorem size_top k i : (3<=k)%nat -> Z.of_nat (PL k i)<=2^(2*(Z.of_nat k+Z.of_nat i)+4).
Proof.
 intro K. pose proof (size_at k i K) as E. rewrite Z.pow_add_r,Z.pow_mul_r by lia. change (2^2) with 4. change (2^4) with 16. rewrite Z.pow_add_r,<-!p4_eq by lia.
 pose proof (four_pos k). pose proof (four_pos i).
 replace (p4 i*(46*p4 k-8)) with (46*(p4 k*p4 i)-8*p4 i) in E by ring.
 assert (0<=p4 k*p4 i) by (apply Z.mul_nonneg_nonneg;(clear - H H0;lia)). lia.
Qed.
(* The same small price controls clearance and the two exceptional
   fee bands. It grows by a factor of ten, while P grows by four. *)
Theorem price_cone k i : (4<=k)%nat ->
  let p := Z.of_nat (PL k (S i)) in
  19*p <= -3*cT k i <= p*p /\ 1000 <= p.
Proof.
  intro K. induction i as [|i IH]; intro p.
  - pose proof (size_at k 1 ltac:(lia)) as E. change (p4 1) with 4 in E. fold p in E.
    cbn [cT]. unfold c2z. pose proof (size_level.uK_l k ltac:(lia) : p4 k = _) as L. set (u := p4 k) in *.
    assert (U : 256 <= u) by exact (compare_p4 4 k K).
    assert (G : 2000*p <= p*p) by (apply Z.mul_le_mono_nonneg_r; lia). lia.
  - cbv zeta in IH. cbn [cT].
    assert (E : p = 4*Z.of_nat (PL k (S i))+8).
    { unfold p. change (PL k (S (S i))) with (Pnx (PL k (S i))). unfold Pnx. lia. }
    rewrite E. lia.
Qed.
End cut_price.

Module cut_date.
Import row_table.
Local Open Scope nat_scope.
(* The date bound after a change of scale.
   Adding three to the date turns u -> 4*u+9 into multiplication by four.
   At depth i each elapsed step fixes 8*2^i digits. The same count pays
   for the toll test, the age of a row and its fee three dates earlier. *)
(* The date u comes after the last paid date of the entry i. *)
Definition dateOK k i u := root_turn.bound_age (k-3-i)<u.
Lemma date_low k i u : dateOK k i u -> i+4<=k -> 49<=u.
Proof.
 unfold dateOK. intros D I. replace (k-3-i) with (S (k-4-i)) in D by lia. cbn [root_turn.bound_age] in D.
 pose proof (root_turn.age_floor (k-4-i)). lia.
Qed.
Lemma elapsed k i u t : i+4<=k -> dateOK k i u -> u<=2*t+3 ->
 k+i+11<=2^i*t.
Proof.
 unfold dateOK. intros I D T. replace (k-3-i) with (S (k-4-i)) in D by lia. set (e:=k-4-i) in *.
 assert (Half:22*4^e<=t).
 { pose proof (root_turn.bound_exact (S e)) as E. rewrite Nat.pow_succ_r' in E.
   clear I. clearbody e. pose proof (Nat.pow_gt_lin_r 4 e ltac:(lia)). lia. }
 assert (N:i+e<2^i*4^e).
 { replace (4^e) with (2^(2*e)) by (rewrite Nat.pow_mul_r;reflexivity).
   rewrite <-Nat.pow_add_r. pose proof (Nat.pow_gt_lin_r 2 (i+2*e) ltac:(lia)). lia. }
 pose proof (Nat.mul_le_mono_l _ _ (2^i) Half). lia.
Qed.
Local Open Scope Z_scope.
(* The mass of a price is divisible by the growth of its u-j ordinary
   visits. Measured from the fixed point cT of the row it is l-1 times the
   distance of the price, and l-1 is odd. So these visits settle the low
   8*(k+i+10) digits of the price, at the root and at every row above it. *)
Theorem price_digits k i r u j : let d:=mkLd k i in
  (i+4<=k)%nat -> (k+i+10<=2^i*(u-j))%nat ->
  (p4 (8*(k+i+10)) | row_order.valueAt d r u j - cT k i).
Proof.
 intros d I G. assert (J:(j<=u)%nat) by lia. set (h:=(8*(k+i+10)-1)%nat). replace (8*(k+i+10))%nat with (S h) by (unfold h;lia). set (x:=row_order.valueAt d r u j).
 assert (B:(2*S h<=size_level.PbK k)%nat).
 { pose proof (cut_price.line_pow k ltac:(lia)). pose proof (size_level.uK_l k ltac:(lia) : p4 k = _). unfold size_level.PbK,size_level.P0K,h. lia. }
 assert (C:(row_gaps.mZ h | kapT k i+(lamT i-1)*cT k i)) by (apply Z.mod_divide;[pose proof (row_gaps.mZ_pos h);lia|exact (res_tower k h i ltac:(lia) B)]).
 assert (M:(row_gaps.mZ h | row_order.capital d x)).
 { unfold x. rewrite (row_order.mass_mark d r u j). apply Z.divide_mul_l,Z.divide_mul_r,row_target.scale_age.
   unfold row_target.speed,h. rewrite <-Nat.mul_assoc. lia. }
 apply (Gauss _ (lamT i-1)).
 - replace ((lamT i-1)*(x-cT k i)) with (row_order.capital d x-(kapT k i+(lamT i-1)*cT k i)) by (change (row_order.capital d x) with ((lamT i-1)*x+kapT k i);ring). exact (Z.divide_sub_r _ _ _ M C).
 - unfold row_gaps.mZ. rewrite p4_eq. apply rel_prime_sym,rel_prime_Zpower_r;[lia|]. destruct (row_target.lam_four i) as [q E]. rewrite E.
   apply bezout_rel_prime. apply (Bezout_intro _ _ _ (-1) q). ring.
Qed.
End cut_date.
