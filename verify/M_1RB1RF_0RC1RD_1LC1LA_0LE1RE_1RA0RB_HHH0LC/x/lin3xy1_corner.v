(* lin3xy1_corner (stage lin3xy1): WHAT GAP_corner SAYS.  l = lamT (i+1), W = massR k i, T = 16336*threshold k (i+1), u = date - 1, a = u/2 the row's own marker one date before its date.
   corner_is  : row_corner k m i  <->  slot 0 or 1  /\  T <= (4l-3)^(a+1) l^(u-a-1) W        (one marker MORE than the row has at that date).
   corner_win : then the price at the row's own marker is under T (that is what the date means) and at least l/(4l-3) of it: l T <= (4l-3) price < (4l-3) T.  A window of two bits.
   No tape: a condition on where the ceiling falls between two dates.  lin3xy1_cover.line_level3 does not need it. *)
From L3 Require lin3yb1_date lin3yb1_kind lin3e555_order lin3e27_geo lin3e39_inst lin3e40_w4 lin3e304_many lin3e565_seed lin3e565_tail lin3w11_mass.
From Coq Require Import Arith ZArith Lia.
Local Open Scope Z_scope.
Local Notation lG := lin3yb1_date.lG.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation T k i := (16336*lin3e304_many.threshold k (S i)).
Lemma gain_one l u a : (S a<=u)%nat -> l*lin3e555_order.gainAt l u (S a)=(4*l-3)*lin3e555_order.gainAt l u a.
Proof.
 intro A. unfold lin3e555_order.gainAt,lin3e27_geo.muL. replace (Z.of_nat (S a)) with (Z.of_nat a+1) by lia. replace (Z.of_nat (u-a)) with (Z.of_nat (u-S a)+1) by lia.
 rewrite !Z.pow_add_r,!Z.pow_1_r by lia. ring.
Qed.
Theorem corner_is k m i : (9<=lin3yb1_date.lU k m i)%nat -> let u:=(lin3yb1_date.lU k m i-1)%nat in
 lin3yb1_kind.row_corner k m i <-> (lin3yb1_date.sl (lin3yb1_date.lU k m i)<=1)%nat /\ T k i<=lG k i u (S (u/2)).
Proof.
 intros U9 u. unfold lin3yb1_kind.row_corner. pose proof (lin3yb1_date.split_date _ U9) as (E & Q). unfold lin3e565_seed.thirdDate in E.
 set (h:=lin3e565_tail.thirdLength (lin3yb1_date.lU k m i)) in *. set (q:=lin3yb1_date.sl (lin3yb1_date.lU k m i)) in *.
 assert (Eu:u=(8+4*h+q)%nat) by (unfold u;lia). rewrite Eu. split;intros (A & B);(split;[exact A|]).
 - replace ((8+4*h+q)/2)%nat with (4+2*h)%nat by (apply (Nat.div_unique _ 2 _ q);lia). exact B.
 - replace ((8+4*h+q)/2)%nat with (4+2*h)%nat in B by (apply (Nat.div_unique _ 2 _ q);lia). exact B.
Qed.
Theorem corner_win k m i : (9<=lin3yb1_date.lU k m i)%nat -> lin3yb1_kind.row_corner k m i -> let u:=(lin3yb1_date.lU k m i-1)%nat in
 lG k i u (u/2)<T k i /\ lamT (S i)*T k i<=(4*lamT (S i)-3)*lG k i u (u/2).
Proof.
 intros U9 C u. apply (corner_is k m i U9) in C. destruct C as (_ & C). fold u in C. split.
 - apply lin3yb1_date.ok_mass. apply (proj2 (proj2 (lin3yb1_date.date_line k m i))). unfold u. lia.
 - pose proof (gain_one (lamT (S i)) u (u/2) ltac:(pose proof (Nat.div_mod_eq u 2);unfold u in *;lia)) as G. pose proof (lin3e40_w4.lamT_ge (S i)) as L.
   revert C. unfold lG. intro C. rewrite (Z.mul_assoc (4*lamT (S i)-3)),<-G,<-Z.mul_assoc. apply Z.mul_le_mono_nonneg_l;[lia|exact C].
Qed.
