(* lin3xx1_num (lin3xx1, 2026-12-25): THE THIN SET thin7 MISSES A REST WITH THE ROOT'S 2-ADIC RESIDUE.  Pure integers, no machine.
   If 2^V divides 3 g1 + 4304 u + 433 (u = 4^k, 3P = 184 u - 40, V even, V <= 2P + 5), g1 > 0 and 2^V is above 12 thinF P + 16000 u + 5000, then
   no window of lin3xw8b_num.thin7 holds g1:
     (a) g1 < F:              3 g1 + 4304 u + 433 would be a nonzero multiple of 2^V below 2^V;
     (b) need - g1 near 0:    3 (need - g1) - 3200 u - 653 is a multiple of 2^V, so it is 0, but 3200 u + 653 = 1 mod 3;
     (c) e_w windows:         3 e_w - 8 4^(w+1) + 3200 u + 661 is a multiple of 2^V; small, so 0 or impossible by sign; 0 is impossible mod 3.
   above_far: for the odd root's contact (lin3xx0_contact.contact_two_adic), 15 A - 512 X - 8 4^m is never within (2^V - 38400 u - 7860)/3 of 0 when 2m + 3 >= V:
     the one point the congruence leaves, 15 A = 512 X + 8 4^m - 12800 u - 2620, is not a multiple of 3.  PROVED. *)
From Coq Require Import Arith Lia NArith ZArith Znumtheory.
From L3 Require Import lin3b1_jump.
From L3 Require lin3xw8b_num lin3xw8_pick lin3e35_hcr lin3e714_train.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma div_small D R : 0<D -> (D|R) -> -D<R<D -> R=0.
Proof. intros P [r E] B. subst R. assert (r=0) by nia. subst. ring. Qed.
Lemma four_mod3 n : 0<=n -> exists y,4^n=3*y+1.
Proof.
 intro N. pattern n. apply natlike_ind;[exists 0;reflexivity| |exact N].
 intros m M [y E]. exists (4*y+1). rewrite Z.pow_succ_r by exact M. lia.
Qed.
(* where 4^n sits against 2^V = 4^h *)
Lemma tri h n : 0<=h -> 0<=n -> (2^(2*h) | 4^n) \/ 4*4^n=2^(2*h) \/ 16*4^n<=2^(2*h).
Proof.
 intros H N. assert (E:2^(2*h)=4^h) by (rewrite Z.pow_mul_r by lia;reflexivity). rewrite E.
 destruct (Z_le_gt_dec h n) as [L|L].
 - left. replace n with (h+(n-h)) by ring. rewrite Z.pow_add_r by lia. apply Z.divide_mul_l,Z.divide_refl.
 - destruct (Z.eq_dec h (n+1)) as [Q|Q].
   + right;left. rewrite Q,Z.pow_add_r by lia. change (4^1) with 4. ring.
   + right;right. replace h with (n+2+(h-n-2)) by lia. rewrite !Z.pow_add_r by lia. change (4^2) with 16.
     pose proof (Z.pow_pos_nonneg 4 (h-n-2) ltac:(lia) ltac:(lia)). pose proof (Z.pow_pos_nonneg 4 n ltac:(lia) N). nia.
Qed.
Lemma lp3 n : 3*Z.of_N (LpN n)=4^Z.of_nat (S n)-1.
Proof. pose proof (lin3e35_hcr.pow4_L n). lia. Qed.
Section Thin.
Variables (P:nat) (u h g1:Z).
Hypotheses (HP:3*Z.of_nat P=184*u-40) (Hu:exists m,0<=m /\ u=3*m+1) (H0:0<=h) (HV:2*h<=2*Z.of_nat P+5)
 (Hd:(2^(2*h) | 3*g1+4304*u+433)) (Hg:0<g1)
 (Hn:lin3xw8_pick.needR P=8*Z.of_N (LpN (2*P+2))-6*Z.of_nat P-4)
 (Hs:12*lin3xw8b_num.thinF P+16000*u+5000<2^(2*h)).
Local Notation D := (2^(2*h)).
Local Notation F := (lin3xw8b_num.thinF P).
Local Notation R := (3*g1+4304*u+433).
Local Notation Q := (4^Z.of_nat (S (2*P+2))).
Lemma dQ : (D | Q).
Proof. rewrite Z.pow_mul_r by lia. change (2^2) with 4. replace (Z.of_nat (S (2*P+2))) with (h+(Z.of_nat (S (2*P+2))-h)) by ring. rewrite Z.pow_add_r by lia. apply Z.divide_mul_l,Z.divide_refl. Qed.
Lemma need3 : 3*lin3xw8_pick.needR P=8*Q-8-18*Z.of_nat P-12.
Proof. rewrite Hn. pose proof (lp3 (2*P+2)). lia. Qed.
Lemma win_a : ~(g1<F).
Proof. intro L. pose proof (lin3xw8b_num.low_F P 0 ltac:(lia)) as (F0 & _). destruct Hu as (m & M & Em). pose proof (div_small D R ltac:(lia) Hd ltac:(lia)). lia. Qed.
Lemma win_b : ~(-F<lin3xw8_pick.needR P-g1<2*F).
Proof.
 intro B. pose proof need3 as N3. pose proof (lin3xw8b_num.low_F P 0 ltac:(lia)) as (F0 & _). destruct Hu as (m & M & Em).
 assert (Dv:(D | 8*Q-R)) by (apply Z.divide_sub_r;[apply Z.divide_mul_r,dQ|exact Hd]).
 pose proof (div_small D _ ltac:(lia) Dv ltac:(lia)). lia.
Qed.
Lemma win_c w : (w<=2*P+2)%nat ->
 ((w<=2*P+1)%nat /\ -13<lin3xw8_pick.eW P w (Z.to_N g1)<lin3xw8b_num.lowW w) \/ lin3xw8b_num.midW w (lin3xw8_pick.eW P w (Z.to_N g1)) -> False.
Proof.
 intros W Ws. pose proof need3 as N3. destruct (lin3xw8b_num.low_F P w W) as (F0 & Lw). destruct Hu as (m & M & Em).
 pose proof (lp3 w) as Lp. set (Y:=4^Z.of_nat (S w)) in *. destruct (four_mod3 (Z.of_nat (S w)) ltac:(lia)) as (y & Ey). fold Y in Ey.
 assert (Y0:0<Y) by (apply Z.pow_pos_nonneg;lia).
 assert (Ew:3*lin3xw8_pick.eW P w (Z.to_N g1)=R+8*Y-8*Q-3200*u-661) by (unfold lin3xw8_pick.eW;rewrite Z2N.id by lia;lia).
 assert (Dz:(D | 3*lin3xw8_pick.eW P w (Z.to_N g1)-8*Y+3200*u+661)).
 { replace (3*lin3xw8_pick.eW P w (Z.to_N g1)-8*Y+3200*u+661) with (R-8*Q) by lia. apply Z.divide_sub_r;[exact Hd|apply Z.divide_mul_r,dQ]. }
 set (e:=lin3xw8_pick.eW P w (Z.to_N g1)) in *. unfold lin3xw8b_num.lowW,lin3xw8b_num.midW in *. fold e in Ws.
 destruct (tri h (Z.of_nat (S w)) H0 ltac:(lia)) as [T|[T|T]];fold Y in T.
 - assert (Dy:(D | 3*e+3200*u+661)) by (replace (3*e+3200*u+661) with ((3*e-8*Y+3200*u+661)+8*Y) by ring;apply Z.divide_add_r;[exact Dz|apply Z.divide_mul_r,T]).
   destruct Ws as [(_ & A & B)|(A & B)].
   + pose proof (div_small D _ ltac:(lia) Dy ltac:(lia)). lia.
   + assert (Dy2:(D | 3*(e-Y+1)+3200*u+658)) by (replace (3*(e-Y+1)+3200*u+658) with ((3*e+3200*u+661)-3*Y) by ring;apply Z.divide_sub_r;[exact Dy|apply Z.divide_mul_r,T]).
     pose proof (div_small D _ ltac:(lia) Dy2 ltac:(lia)). lia.
 - destruct Ws as [(_ & A & B)|(A & B)].
   + assert (Dy:(D | 3*e+3200*u+661)) by (replace (3*e+3200*u+661) with ((3*e-8*Y+3200*u+661)+2*D) by lia;apply Z.divide_add_r;[exact Dz|apply Z.divide_mul_r,Z.divide_refl]).
     pose proof (div_small D _ ltac:(lia) Dy ltac:(lia)). lia.
   + assert (Dy:(D | 3*e+3200*u+661)) by (replace (3*e+3200*u+661) with ((3*e-8*Y+3200*u+661)+2*D) by lia;apply Z.divide_add_r;[exact Dz|apply Z.divide_mul_r,Z.divide_refl]).
     assert (Dy2:(D | 3*(e-Y+1)+3200*u+658+3*Y)) by (replace (3*(e-Y+1)+3200*u+658+3*Y) with (3*e+3200*u+661) by ring;exact Dy).
     pose proof (div_small D _ ltac:(lia) Dy2 ltac:(lia)). lia.
 - destruct Ws as [(_ & A & B)|(A & B)].
   + pose proof (div_small D _ ltac:(lia) Dz ltac:(lia)). lia.
   + pose proof (div_small D _ ltac:(lia) Dz ltac:(lia)). lia.
Qed.
Theorem thin7_none : ~lin3xw8b_num.thin7 P (Z.to_N g1).
Proof.
 unfold lin3xw8b_num.thin7. rewrite Z2N.id by lia. intros [A|[B|(w & _ & W & _ & Ws)]].
 - exact (win_a A).
 - exact (win_b B).
 - exact (win_c w W Ws).
Qed.
End Thin.
(* the thinAbove point: not a multiple of 3 *)
Theorem above_far V P u x m : 0<=V -> 0<=m -> V<=2*P -> V<=2*m+3 -> 3*P=184*u-40 -> (exists j,0<=j /\ u=3*j+1) -> (2^V | 3*x+1192*u+23) ->
 2^V<=Z.abs (3*(15*(12*P+16+4*x)-512*4^P-8*4^m)+38400*u+7860).
Proof.
 intros V0 M0 VP Vm HP [j (J0 & Ej)] Hd. set (D:=2^V). assert (D0:0<D) by (apply Z.pow_pos_nonneg;lia).
 assert (dX:(D | 4^P)).
 { unfold D. replace (4^P) with (2^(2*P)) by (rewrite Z.pow_mul_r by lia;reflexivity). replace (2*P) with (V+(2*P-V)) by lia. rewrite Z.pow_add_r by lia. apply Z.divide_mul_l,Z.divide_refl. }
 assert (dM:(D | 8*4^m)).
 { unfold D. replace (8*4^m) with (2^(2*m+3)) by (rewrite Z.pow_add_r,Z.pow_mul_r by lia;change (2^3) with 8;change (2^2) with 4;ring). replace (2*m+3) with (V+(2*m+3-V)) by lia. rewrite Z.pow_add_r by lia. apply Z.divide_mul_l,Z.divide_refl. }
 set (W:=3*(15*(12*P+16+4*x)-512*4^P-8*4^m)+38400*u+7860).
 assert (Dw:(D | W)).
 { replace W with (60*(3*x+1192*u+23)-1536*4^P-3*(8*4^m)) by (unfold W;lia).
   apply Z.divide_sub_r;[apply Z.divide_sub_r;[apply Z.divide_mul_r;exact Hd|apply Z.divide_mul_r;exact dX]|apply Z.divide_mul_r;exact dM]. }
 destruct (four_mod3 P ltac:(lia)) as (y1 & E1). destruct (four_mod3 m M0) as (y2 & E2).
 assert (Wn:W<>0) by (unfold W;lia).
 destruct Dw as [r Er]. destruct (Z.eq_dec r 0) as [R0|R0];[subst r;lia|]. rewrite Er. rewrite Z.abs_mul. assert (0<Z.abs r) by lia. rewrite (Z.abs_eq D) by lia. nia.
Qed.
