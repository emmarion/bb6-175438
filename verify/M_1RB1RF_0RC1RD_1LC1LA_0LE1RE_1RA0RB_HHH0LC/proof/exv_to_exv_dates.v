(* 4 former files, each a module of its old name. *)
From L3 Require lin3w11_mass.
From Coq Require Import Arith List NArith ZArith Lia.
From L3 Require Import c5_to_xv5_slot e221_to_e308_gate e237_to_xx0_contact e270_to_e615_leaf e311_to_e525_entry e318_to_i23_rows e37_to_e127_toti
 e39_to_w48_pow e495_to_e498_short e726_to_xu2_inst e83_to_e105_model ex4_to_xp0_read exv_to_exv_law exv_to_zg_exit xe2_to_xy4_adic.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3xw9_num.
(* Bounds for the top of the stack, in units of 1/24 bit. *)
(* B x y a b bounds x from below and y from above. In the applications,
   x and y are a lower and upper estimate of the same quantity. Taking
   24th powers lets us keep enough precision using only integer exponents. *)
Import lin3e39_inst lin3e27_geo lin3w11_mass.
Local Opaque lamT.
Definition bits := 24.

Definition B (x y a b:Z) := 0<=a /\ 0<=b /\ 0<=x /\ 0<=y /\ 2^a<=x^bits /\ y^bits<=2^b.
Lemma Bcmp x y a b z w c d : B x y a b -> B z w c d -> b<=c -> y<=z.
Proof.
 intros (_ & _ & _ & Y & _ & U) (_ & _ & Z0 & _ & L & _) H.
 apply (Z.pow_le_mono_l_iff _ _ 24 Y Z0 ltac:(lia)).
 exact (Z.le_trans _ _ _ U (Z.le_trans _ _ _ (Z.pow_le_mono_r 2 b c ltac:(lia) H) L)).
Qed.
Lemma Bmul x y a b z w c d : B x y a b -> B z w c d -> B (x*z) (y*w) (a+c) (b+d).
Proof.
 intros (A & F & X & Y & L & U) (C & D & Z0 & W & P & Q).
 unfold B. rewrite !Z.pow_mul_l,!Z.pow_add_r by lia. repeat split;[lia|lia|apply Z.mul_nonneg_nonneg;lia|apply Z.mul_nonneg_nonneg;lia| |].
 - apply Z.mul_le_mono_nonneg;auto;apply Z.pow_nonneg;lia.
 - apply Z.mul_le_mono_nonneg;auto;apply Z.pow_nonneg;lia.
Qed.
Lemma Bpow x y a b n : B x y a b -> 0<=n -> B (x^n) (y^n) (a*n) (b*n).
Proof.
 intros (A & F & X & Y & L & U) N. unfold B.
 assert (0<=bits) by (unfold bits;lia). rewrite <-!Z.pow_mul_r by lia. replace (n*bits) with (bits*n) by lia. rewrite !Z.pow_mul_r by lia.
 repeat split;try apply Z.mul_nonneg_nonneg;try apply Z.pow_nonneg;try lia;apply Z.pow_le_mono_l;split;try apply Z.pow_nonneg;lia.
Qed.
Lemma B2 x : 0<=x -> B (2^x) (2^x) (24*x) (24*x).
Proof.
 intro X. unfold B. replace (24*x) with (x*24) by lia. rewrite Z.pow_mul_r by lia.
 unfold bits. repeat split;[lia|lia|apply Z.pow_nonneg;lia|apply Z.pow_nonneg;lia|reflexivity|reflexivity].
Qed.
Lemma Bconst x y a b : 0<=a -> 0<=x -> 0<=y -> 0<=b -> 2^a<=x -> y<=2^b -> B x y (24*a) (24*b).
Proof.
 intros. unfold B. replace (24*a) with (a*24) by lia. replace (24*b) with (b*24) by lia.
 rewrite !Z.pow_mul_r by lia. repeat split;[lia|lia|lia|lia| |];unfold bits;apply Z.pow_le_mono_l;split;try apply Z.pow_nonneg;lia.
Qed.
Lemma Bfit x y a b x' y' : B x y a b -> x<=x' -> 0<=y'<=y -> B x' y' a b.
Proof.
 intros (A & F & X & Y & L & U) I J. unfold B. repeat split;try lia.
 - exact (Z.le_trans _ _ _ L (Z.pow_le_mono_l x x' 24 ltac:(lia))).
 - exact (Z.le_trans _ _ _ (Z.pow_le_mono_l y' y 24 J) U).
Qed.
Lemma B4 k : B (4^Z.of_nat k) (4^Z.of_nat k) (48*Z.of_nat k) (48*Z.of_nat k).
Proof.
 replace (48*Z.of_nat k) with (24*(2*Z.of_nat k)) by lia. pose proof (B2 (2*Z.of_nat k) ltac:(lia)) as H.
 rewrite Z.pow_mul_r in H by lia. change (2^2) with 4 in H. exact H.
Qed.
Definition f j := 4^Z.of_nat j.
Lemma fs j : f (S j)=4*f j. Proof. unfold f. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. reflexivity. Qed.
Lemma fp j : 1+Z.of_nat j<=f j. Proof. induction j;[vm_compute;discriminate|rewrite fs;lia]. Qed.
(* Each step multiplies the previous fourth power by at most 16.
   For the lower bound the same step works after subtracting one.
   The offset -32 solves 4*(-32)+24*4 = -32. *)
Definition lo j := 3583*f j-32.
Definition hi j := 3584*f j-32.
Lemma lamp j : B (lamT (S j)-1) (lamT (S j)) (lo j) (hi j).
Proof.
 induction j as [|j IH].
 - unfold B,lo,hi,f. repeat split;vm_compute;discriminate.
 - unfold lo,hi in *. rewrite fs.
   pose proof (Bmul _ _ _ _ _ _ _ _ (B2 4 ltac:(lia)) (Bpow _ _ _ _ 4 IH ltac:(lia))) as T.
   replace (3583*(4*f j)-32) with (24*4+(3583*f j-32)*4) by lia.
   replace (3584*(4*f j)-32) with (24*4+(3584*f j-32)*4) by lia.
   refine (Bfit _ _ _ _ _ _ T _ _). all: change (2^4) with 16.
   all: change (lamT (S (S j))) with ((lamT (S j)*(4*lamT (S j)-3))^2).
   all: pose proof (lin3e40_w4.lamT_ge (S j)) as L; clear - L;set (l:=lamT (S j)) in *;clearbody l.
   + assert (0<=40*l^3-87*l^2+64*l-17) by nia. nia.
   + split;nia.
Qed.

Arguments Bmul {x y a b z w c d}.
Arguments Bpow {x y a b} n.
Local Notation KHI2 := lin3h87_block.KHI2.
Local Notation KLO2 := lin3h87_block.KLO2.
Definition KH : Z := lin3h78_sharp.fHi lam2*((muL lam2*lam2^2)*(lin3h78_sharp.mHi*(17*(2^50*(1479*1021^3))*9601))).
Definition KLc : Z := lin3h78_sharp.fLo lam2*((muL lam2*lam2^2)*(lin3h78_sharp.mLo*(17*(2^50*(1479*1021^3))*9600))).
Lemma kh_form k : KHI2 k=KH*(87+30*4^Z.of_nat k).
Proof. unfold lin3h87_block.KHI2,KH. rewrite lin3exd_stop.Yq_closed. ring. Qed.
Lemma kl_form k : KLO2 k=KLc*(87+30*4^Z.of_nat k).
Proof. unfold lin3h87_block.KLO2,KLc. rewrite lin3exd_stop.Yq_closed. ring. Qed.
(* In KL and KU the next factor is between 2^33 and 2^34 times
   lambda^15. Summing the exponents gives the geometric sum
   15*(1+4+...+4^(j-1)) = 5*(4^j-1). *)
Local Opaque KH KLc lin3h87_block.KHI2 lin3h87_block.KLO2.
Definition klo k j := 24*(755+2*Z.of_nat k+13*Z.of_nat j)+5*3583*(f j-1).
Definition khi k j := 24*(763+2*Z.of_nat k+14*Z.of_nat j)+5*3584*(f j-1).
Lemma Kbounds k j : B (KL k j) (KU k j) (klo k j) (khi k j).
Proof.
 unfold klo,khi. induction j as [|j IH].
 - cbn [KU KL]. rewrite kh_form,kl_form. change (f 0) with 1.
   assert (R:B KLc KH (24*755) (24*756)) by (apply Bconst;vm_compute;discriminate).
   assert (C:B (87+30*f k) (87+30*f k) (48*Z.of_nat k) (24*7+48*Z.of_nat k)).
   { pose proof (fp k) as F.
     replace (48*Z.of_nat k) with (24*0+48*Z.of_nat k) at 1 by lia.
     assert (I:B 1 128 (24*0) (24*7)) by (apply Bconst;vm_compute;discriminate).
     refine (Bfit _ _ _ _ _ _ (Bmul I (B4 k)) _ _);fold (f k);lia. }
   replace (24*(755+2*Z.of_nat k+13*Z.of_nat 0)+5*3583*(1-1)) with (24*755+48*Z.of_nat k) by lia.
   replace (24*(763+2*Z.of_nat k+14*Z.of_nat 0)+5*3584*(1-1)) with (24*756+(24*7+48*Z.of_nat k)) by lia.
   exact (Bmul R C).
 - cbn [KU KL]. rewrite fs.
   assert (P:B (lamT (S j)) (lamT (S j)) (3583*f j-32) (3584*f j-32)).
   { refine (Bfit _ _ _ _ _ _ (lamp j) _ _);pose proof (lin3e40_w4.lamT_ge (S j));lia. }
   assert (C:B (2^24*1022) (2^34) (24*33) (24*34)) by (apply Bconst;vm_compute;discriminate).
   pose proof (Bmul (Bmul C (Bpow 15 P ltac:(lia))) IH) as H.
   replace (24*(755+2*Z.of_nat k+13*Z.of_nat (S j))+5*3583*(4*f j-1)) with
     (24*33+(3583*f j-32)*15+(24*(755+2*Z.of_nat k+13*Z.of_nat j)+5*3583*(f j-1))) by lia.
   replace (24*(763+2*Z.of_nat k+14*Z.of_nat (S j))+5*3584*(4*f j-1)) with
     (24*34+(3584*f j-32)*15+(24*(763+2*Z.of_nat k+14*Z.of_nat j)+5*3584*(f j-1))) by lia.
   exact H.
Qed.
End lin3xw9_num.

Module lin3xw9_base.
(* The price and threshold bounds now have exponents affine in 4^j and j
   along each diagonal k = j+e. The final tests use linear arithmetic.
   The upper bound also covers the smaller mass used on a line. *)
Import lin3e39_inst lin3e27_geo lin3w11_mass lin3e555_order lin3xw9_num.
Local Notation pK := lin3e83_law.pK.
Local Opaque lamT.
Definition gl j h i := 48*Z.of_nat i+lo j*Z.of_nat h.
Definition gh j h i := 48*Z.of_nat i+hi j*Z.of_nat h.
Local Notation g := (fun j => gainAt (lamT (S j))).
Lemma Gbounds j h i : (i<=h)%nat -> B (g j h i) (g j h i) (gl j h i) (gh j h i).
Proof.
 intro I. pose proof (lin3e40_w4.lamT_ge (S j)) as L.
 assert (A:B (lamT (S j)) (lamT (S j)) (lo j) (hi j)) by (refine (Bfit _ _ _ _ _ _ (lamp j) _ _);lia).
 assert (M:B (muL (lamT (S j))) (muL (lamT (S j))) (24*2+lo j) (24*2+hi j)).
 { refine (Bfit _ _ _ _ _ _ (Bmul (B2 2 ltac:(lia)) (lamp j)) _ _);unfold muL;change (2^2) with 4;lia. }
 unfold gl,gh.
 replace (48*Z.of_nat i+lo j*Z.of_nat h) with ((24*2+lo j)*Z.of_nat i+lo j*Z.of_nat (h-i)) by (rewrite Nat2Z.inj_sub by lia;ring).
 replace (48*Z.of_nat i+hi j*Z.of_nat h) with ((24*2+hi j)*Z.of_nat i+hi j*Z.of_nat (h-i)) by (rewrite Nat2Z.inj_sub by lia;ring).
 exact (Bmul (Bpow _ M (Zle_0_nat i)) (Bpow _ A (Zle_0_nat (h-i)))).
Qed.
Definition tl k j := lo j + 24*(36+16*Z.of_nat j)+24*pK k.
Definition th k j := hi j + 24*(36+16*Z.of_nat j)+24*pK k.
Lemma Top k j : B ((lamT (S j)-1)*cR j*2^pK k) (lamT (S j)*cR j*2^pK k) (tl k j) (th k j).
Proof. exact (Bmul (Bmul (lamp j) (B2 (36+16*Z.of_nat j) ltac:(lia))) (B2 (pK k) (Zle_0_nat _))). Qed.
Arguments Bcmp {x y a b z w c d}.
Lemma safe k j h : 24*13+(gh j h (h/2)+khi k j)<=24*10+tl k j -> lin3w11_rows.safeN k j h.
Proof.
 intro T. unfold lin3w11_rows.safeN,lin3w11_rows.topN. rewrite lin3w13_rootg.bp_form.
 assert (C:B 1 4097 (24*0) (24*13)) by (apply Bconst;vm_compute;discriminate).
 exact (Bcmp (Bmul C (Bmul (Gbounds j h (h/2) ltac:(apply Nat.Div0.div_le_upper_bound;lia)) (Kbounds k j))) (Bmul (B2 10 ltac:(lia)) (Top k j)) T).
Qed.
Lemma period j e : (1<=e)%nat -> 3*pK (j+e)=23*f j*f e-11.
Proof.
 intro E. rewrite lin3exd_stop.pK_closed by lia. rewrite Nat2Z.inj_add,Z.pow_add_r by lia. unfold f. ring.
Qed.
(* Even the lighter line is above the ceiling at the final date.
   The constant includes the factor of 16 in the ordinary price test. *)
Theorem high_last_scaled j a : 0<=a<=2^24 ->
 a*(lamT (S j)*cR j*lin3e309_factors.base_power (j+5))<=g j 49%nat 24%nat*KL (j+5) j.
Proof.
 intros A. rewrite lin3w13_rootg.bp_form.
 assert (C:B 1 a (24*0) (24*24)) by (apply Bconst;try lia;change (2^0) with 1;lia).
 refine (Bcmp (Bmul C (Top (j+5) j)) (Bmul (Gbounds j 49 24 ltac:(lia)) (Kbounds (j+5) j)) _).
 pose proof (fp j). pose proof (period j 5 ltac:(lia)) as P. change (f 5) with 1024 in P.
 unfold gl,klo,th,lo,hi. change (Z.of_nat 49) with 49. change (Z.of_nat 24) with 24. lia.
Qed.
Theorem high_last j : lin3w11_rows.highN (j+5) j 49 (49/2).
Proof. exact (high_last_scaled j 16 ltac:(change (2^24) with 16777216;lia)). Qed.
Theorem high_last_light j :
 16*16336*(lamT (S j)*cR j*lin3e309_factors.base_power (j+5))<=g j 49%nat 24%nat*KL (j+5) j.
Proof. exact (high_last_scaled j (16*16336) ltac:(change (2^24) with 16777216;lia)). Qed.
End lin3xw9_base.

Module lin3xw7_top.
(* All depths, including the final three, satisfy one price bound. *)
Import lin3xw9_num lin3xw9_base.
Local Notation Lk := lin3xw3_top.Lk.
Local Notation D := lin3xw3_top.dateFloor.
Theorem safe_depth k j : (j+4<=k)%nat ->
 lin3w11_rows.safeN k j (D (k-4-j)-1).
Proof.
 intro K. set (d:=(k-4-j)%nat). replace k with (j+(d+4))%nat by (unfold d;lia).
 apply safe. pose proof (period j (d+4) ltac:(lia)) as P.
 assert (E:f (d+4)=f d*256).
 { unfold f. rewrite Nat2Z.inj_add,Z.pow_add_r by lia. reflexivity. }
 rewrite E in P. unfold gh,khi,tl,hi,lo.
 pose proof (fp j) as J. pose proof (fp d) as F.
 pose proof (lin3xw3_top.scaled d) as Bound.
 assert (Ez:Z.of_nat (4^d)=f d) by (rewrite Nat2Z.inj_pow;reflexivity).
 set (h:=(D d-1)%nat) in *.
 assert (Range:64*(Z.of_nat h+4)<=841*f d<64*(Z.of_nat h+5)) by (unfold h;lia).
 pose proof (Z.mul_le_mono_nonneg_l _ _ (f j) ltac:(lia) (proj1 Range)).
 assert (X:f j<=f j*f d) by nia.
 pose proof (Nat.Div0.mul_div_le h 2). lia.
Qed.
Theorem safe_all k j : (j+5<=k)%nat -> lin3w11_rows.safeN k j (Lk (k-5-j)-1).
Proof.
 intro K. unfold Lk. replace (S (k-5-j)) with (k-4-j)%nat by lia. apply safe_depth. lia.
Qed.
Lemma Lk_pos d : (49<=Lk d)%nat.
Proof. unfold Lk. pose proof (lin3xw3_top.scaled (S d)) as B. rewrite Nat.pow_succ_r' in B.
 pose proof (Nat.pow_gt_lin_r 4 d ltac:(lia)). lia. Qed.
End lin3xw7_top.

Module lin3exv_dates.
(* From the price of a row to the start value of the next row, at the dates where an extra visit can occur (linked: see lin3exv_edge).
   extra_row : a row at a date u = 0 mod 4 (price x): the next row's marker 0 at the date thirdLength u = (u-9)/4 is four times x
   extra_root : root date C = 3 mod 4 (contact x): row two's marker 0 at the date finalK k + 1 is four times x
   ordinary_row : one date earlier the next row's marker 0 is at most 2 X, X = 4^P of that row
   ordinary_root : the same for row two after the root
   "Four times" is up to the small error that lin3exv_edge.four_between states. *)
Import lin3e27_geo lin3e38_k2 lin3e39_inst lin3e40_w4 lin3e41_tow lin3e223_place lin3e257_measured lin3e504_hist lin3e547_product lin3e555_order lin3e570_row
 lin3e573_order lin3w11_mass lin3w11_rows lin3exv_rows lin3exv_edge.
Local Notation rootDate := lin3e671_law.rootDate.
Local Opaque lamT kapT.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation contact := lin3x05_guard.contact.
Local Notation thirdLength := lin3e565_tail.thirdLength.
Lemma quarter u : (u mod 4=0)%nat -> (12<=u)%nat -> exists t,(3<=t)%nat /\ u=(4*t)%nat /\ (u/2)%nat=(2*t)%nat /\ thirdLength u=(t-3)%nat.
Proof.
 intros M U. exists (u/4)%nat. pose proof (Nat.div_mod u 4 ltac:(lia)) as E. rewrite M in E. set (t:=(u/4)%nat) in *. clearbody t.
 assert (T:(3<=t)%nat) by lia. split;[exact T|]. split;[lia|]. split.
 - symmetry. apply (Nat.div_unique u 2 (2*t) 0);lia.
 - unfold lin3e565_tail.thirdLength. symmetry. apply (Nat.div_unique (u-9) 4 (t-3) 3);lia.
Qed.
Theorem extra_row k j d r d' r' u : (6<=k)%nat -> isRow k j d r -> isRow k (S j) d' r' -> (u mod 4=0)%nat -> (12<=u)%nat ->
 linked k (S j) (rowPrice d r u) (valueAt d' r' (thirdLength u) 0).
Proof.
 intros K R R' M U. destruct (quarter u M U) as (t & T & E & H & L). change (rowPrice d r u) with (valueAt d r u (u/2)). rewrite H,L,E. exact (row_linked k j d r d' r' t K R R' T).
Qed.
Theorem extra_root k d' r' : (6<=k)%nat -> isRow k 0 d' r' -> (rootDate k mod 4=3)%nat -> (12<=rootDate k)%nat ->
 linked k 0 (contact k) (valueAt d' r' (S (finalK k)) 0).
Proof.
 intros K R' M U. unfold lin3x05_guard.contact,lin3e259_index.markerAt,lin3e668_law.finalCall. cbv zeta.
 set (C:=rootDate k) in *. clearbody C. pose proof (Nat.div_mod C 4 ltac:(lia)) as E. rewrite M in E. set (t:=(C/4)%nat) in *. clearbody t.
 assert (H:(2-2+(C+1)/2)%nat=(2*S t)%nat) by (symmetry;rewrite Nat.sub_diag,Nat.add_0_l;apply (Nat.div_unique (C+1) 2 (2*S t) 0);lia).
 assert (L:S ((C-12)/4)=(S t-3)%nat) by (assert (Q:((C-12)/4)%nat=(t-3)%nat) by (symmetry;apply (Nat.div_unique (C-12) 4 (t-3) 3);lia);lia).
 rewrite H,L. replace C with (4*S t-1)%nat by lia. exact (root_linked k d' r' (S t) K R' ltac:(lia)).
Qed.
(* The ordinary last date. *)

Theorem ordinary_row k j d r d' r' h : (6<=k)%nat -> isRow k j d r -> isRow k (S j) d' r' -> (12<=h)%nat -> 4*rowPrice d r h<=4^Z.of_nat (dP d) ->
 valueAt d' r' (thirdLength (S h)-1) 0<=2*4^Z.of_nat (dP d').
Proof.
 intros K R R' H V. set (t:=(h/4)%nat). pose proof (Nat.div_mod h 4 ltac:(lia)) as E. fold t in E. pose proof (Nat.mod_upper_bound h 4 ltac:(lia)) as Rm.
 assert (T:(3<=t)%nat) by lia.
 assert (Q:(thirdLength (S h)-1)%nat=(t-3)%nat).
 { unfold lin3e565_tail.thirdLength. assert (Z:((S h-9)/4)%nat=(t-2)%nat) by (symmetry;apply (Nat.div_unique (S h-9) 4 (t-2) (h mod 4));lia). lia. }
 rewrite Q. pose proof (row_linked k j d r d' r' t K R R' T) as Lk.
 assert (Vu:valueAt d r (4*t) (2*t)<=rowPrice d r h).
 { change (rowPrice d r h) with (valueAt d r h (h/2)). apply mark_order;try lia.
   - exact (proj1 R).
   - unfold capital. rewrite (proj2 (proj2 (proj2 (proj2 R)))). exact (Z.lt_le_incl _ _ (massR_pos k j ltac:(lia))).
   - exact (half_le h).
   - apply (Nat.div_le_lower_bound h 2 (2*t));lia. }
 rewrite (proj1 (proj2 (proj2 (proj2 R)))) in V. rewrite (proj1 (proj2 (proj2 (proj2 R')))). exact (next_quarter k (S j) _ _ ltac:(clear - K;lia) Lk ltac:(lia)).
Qed.
(* The root's value one date before its date is at most 4^P/4. *)

Lemma root_quarter k Q : (6<=k)%nat -> (Q<rootDate k)%nat -> 4*valueAt (lowD k 3) (due k 0) Q ((Q+1)/2)<=4^Z.of_nat (upperP k).
Proof.
 intros K H. pose proof (proj1 (lin3e547_product.full_limit k Q) (proj1 (lin3e671_law.root_date k (lin3r_rules.le_4_6 _ K)) Q H)) as F.
 assert (J:((Q+1)/2<=Q \/ Q=0)%nat) by (destruct Q as [|Q];[right;reflexivity|left;apply Nat.div_le_upper_bound;lia]).
 unfold increase,lin3e259_index.markerAt in F. cbv zeta in F. rewrite Nat.sub_diag,Nat.add_0_l in F.
 assert (J2:((Q+1)/2<=Q)%nat) by (destruct J as [J| ->];[exact J|apply le_n]).
 pose proof (root_mass_at k Q ((Q+1)/2)%nat K J2) as E. unfold gainAt in E. change (lamT 0) with lam2 in E. rewrite <-E in F.
 rewrite lin3w13_rootg.limit_form,lin3w13_rootg.m2_form in F. change (kapT k 0) with (kap2K k) in F. change (lam2-1) with 68317413375 in F.
 pose proof (Z.mul_div_le (4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16)) 4 ltac:(lia)) as D.
 revert F D. generalize (valueAt (lowD k 3) (due k 0) Q ((Q+1)/2)) ((4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16))/4) (4^Z.of_nat (upperP k)). clear. intros. lia.
Qed.
Theorem ordinary_root k d' r' : (6<=k)%nat -> isRow k 0 d' r' -> (12<=rootDate k)%nat -> valueAt d' r' (finalK k) 0<=2*4^Z.of_nat (dP d').
Proof.
 intros K R' H. unfold lin3e668_law.finalCall. set (t:=(rootDate k/4)%nat). pose proof (Nat.div_mod (rootDate k) 4 ltac:(lia)) as E. fold t in E.
 pose proof (Nat.mod_upper_bound (rootDate k) 4 ltac:(lia)) as Rm. assert (T:(3<=t)%nat) by lia.
 replace ((rootDate k-12)/4)%nat with (t-3)%nat by (apply (Nat.div_unique (rootDate k-12) 4 (t-3) (rootDate k mod 4));lia).
 pose proof (root_linked k d' r' t K R' T) as Lk. pose proof (root_quarter k (4*t-1) K ltac:(lia)) as V.
 replace ((4*t-1+1)/2)%nat with (2*t)%nat in V by (apply (Nat.div_unique (4*t-1+1) 2 (2*t) 0);lia).
 rewrite (proj1 (proj2 (proj2 (proj2 R')))). exact (next_quarter k 0 _ _ ltac:(clear - K;lia) Lk V).
Qed.
Local Open Scope nat_scope.
End lin3exv_dates.
