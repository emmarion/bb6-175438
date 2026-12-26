(* lin3ya2_wbase, by hand (stage lin3ya2, B2): THE TABLE OF ENTRIES IN LOGARITHMS AT THE WIDTH OF THE BASE.  Precision pw = min (width-2) P0; the logarithms of lin3ya2_wlit are cut down to it.
   tabV k X n: brackets of the entries of the base's own table; tabV_good.  Below width 600 the table is empty (every test then takes the products). *)
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require lin3w08_pow lin3w11_mass lin3xg8_pow lin3ya0_width lin3w48_fast lin3ya0_z_w48_fast.
From L3 Require Import lin3w48_pow lin3w48_c_w11_tests lin3w48_c_w12_level lin3w48_fast lin3xt5_log lin3xt5_row lin3ya0_z_w48_pow lin3ya0_z_w48_c_w11_tests lin3ya0_z_w48_fast lin3ya2_wlog lin3ya2_wrow lin3ya2_wtab lin3ya2_wlit.
Import ListNotations.
Local Open Scope Z_scope.
(* a logarithm cut down to p bits *)
Definition cutU (p a:Z) : Z := - Z.shiftr (-a) (P0-p).
Definition cutD (p a:Z) : Z := Z.shiftr a (P0-p).
Lemma P0_split p : 0<=p<=P0 -> 2^P0=2^p*2^(P0-p). Proof. intro H. rewrite <-Z.pow_add_r by lia. f_equal. lia. Qed.
Lemma cutU_ok p f a : 0<=p<=P0 -> up P0 f a -> up p f (cutU p a).
Proof.
 intros R (O & H). split;[exact O|]. pose proof (val_pos f O) as V. unfold cutU. rewrite Z.shiftr_div_pow2 by lia. set (t:=2^(P0-p)). assert (T:0<t) by (apply Z.pow_pos_nonneg;lia).
 pose proof (Z.mul_div_le (-a) t T) as D. set (c:=- (-a/t)) in *. assert (D2:a<=c*t) by (unfold c;lia). clearbody c. rewrite (P0_split p R) in H. fold t in H.
 rewrite Z.pow_mul_r in H by (try apply Z.pow_nonneg;lia). set (y:=(val f)^2^p) in *. assert (Y:1<=y). { unfold y. rewrite <-(Z.pow_1_l (2^p)) by (apply Z.pow_nonneg;lia). apply Z.pow_le_mono_l. lia. }
 assert (C:0<=c). { destruct (Z.lt_ge_cases c 0) as [N|N];[|exact N]. exfalso. assert (a<0) by nia. rewrite (Z.pow_neg_r 2 a) in H by assumption. pose proof (Z.pow_pos_nonneg y t ltac:(lia) ltac:(lia)). lia. }
 assert (Pc:0<=2^c) by (apply Z.pow_nonneg;lia). assert (Py:0<=y) by lia. apply (Z.pow_le_mono_l_iff _ _ t Py Pc T). apply (Z.le_trans _ _ _ H). rewrite <-Z.pow_mul_r by lia. apply Z.pow_le_mono_r;lia.
Qed.
Lemma cutD_ok p f a : 0<=p<=P0 -> dn P0 f a -> dn p f (cutD p a).
Proof.
 intros R (O & H). split;[exact O|]. pose proof (val_pos f O) as V. unfold cutD. rewrite Z.shiftr_div_pow2 by lia. set (t:=2^(P0-p)). assert (T:0<t) by (apply Z.pow_pos_nonneg;lia).
 pose proof (Z.mul_div_le a t T) as D. set (c:=a/t) in *. clearbody c. rewrite (P0_split p R) in H. fold t in H.
 rewrite Z.pow_mul_r in H by (try apply Z.pow_nonneg;lia). set (y:=(val f)^2^p) in *. assert (Y:1<=y). { unfold y. rewrite <-(Z.pow_1_l (2^p)) by (apply Z.pow_nonneg;lia). apply Z.pow_le_mono_l. lia. }
 destruct (Z.le_gt_cases c 0) as [N|N];[rewrite Z.max_l by exact N;exact Y|]. rewrite Z.max_r by lia.
 assert (Pc:0<=2^c) by (apply Z.pow_nonneg;lia). assert (Py:0<=y) by lia. apply (Z.pow_le_mono_l_iff _ _ t Pc Py T). refine (Z.le_trans _ _ _ _ H). rewrite <-Z.pow_mul_r by lia. apply Z.pow_le_mono_r;lia.
Qed.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Definition pw : Z := Z.min (lin3ya0_width.wB-2) P0.
Definition wideB : bool := 600<=?lin3ya0_width.wB.
Section Wide.
Hypothesis W : 600<=baseW.
Lemma upN_id c e : Z.log2 c<600 -> upN (c,e)=(c,e).
Proof. intro H. unfold upN,upW,cutW. cbv zeta. cbn [fst snd]. rewrite (Z.max_l 0) by lia. reflexivity. Qed.
Lemma dnN_id c e : Z.log2 c<600 -> dnN (c,e)=(c,e).
Proof. intro H. unfold dnN,dnW,cutW. cbv zeta. cbn [fst snd]. rewrite (Z.max_l 0) by lia. reflexivity. Qed.
Lemma mulU_id f g : Z.log2 (fst (mulF f g))<600 -> mulU f g=mulF f g. Proof. intro H. unfold mulU,mulUW. destruct (mulF f g) as (c,e). exact (upN_id c e H). Qed.
Lemma mulD_id f g : Z.log2 (fst (mulF f g))<600 -> mulD f g=mulF f g. Proof. intro H. unfold mulD,mulDW. destruct (mulF f g) as (c,e). exact (dnN_id c e H). Qed.
Lemma lx0 : lxU 0=(lin3e27_geo.lam2,0). Proof. apply upN_id. vm_compute. reflexivity. Qed.
Lemma ld0 : lamD 0=(lin3e27_geo.lam2,0). Proof. apply dnN_id. vm_compute. reflexivity. Qed.
Lemma lx1 : lxU 1=u1.
Proof. change (lxU 1) with (let h:=mulU (lxU 0) (mxU (lxU 0)) in mulU h h). cbv zeta. rewrite lx0. rewrite (mulU_id (lin3e27_geo.lam2,0) (mxU (lin3e27_geo.lam2,0))) by (vm_compute;reflexivity). rewrite mulU_id by (vm_compute;reflexivity). vm_compute. reflexivity. Qed.
Lemma lx2 : lxU 2=u2.
Proof. change (lxU 2) with (let h:=mulU (lxU 1) (mxU (lxU 1)) in mulU h h). cbv zeta. rewrite lx1. rewrite (mulU_id u1 (mxU u1)) by (vm_compute;reflexivity). rewrite mulU_id by (vm_compute;reflexivity). vm_compute. reflexivity. Qed.
Lemma ld1 : lamD 1=d1.
Proof. change (lamD 1) with (let h:=mulD (lamD 0) (muD (lamD 0)) in mulD h h). cbv zeta. rewrite ld0. rewrite (mulD_id (lin3e27_geo.lam2,0) (muD (lin3e27_geo.lam2,0))) by (vm_compute;reflexivity). rewrite mulD_id by (vm_compute;reflexivity). vm_compute. reflexivity. Qed.
Lemma ld2 : lamD 2=d2.
Proof. change (lamD 2) with (let h:=mulD (lamD 1) (muD (lamD 1)) in mulD h h). cbv zeta. rewrite ld1. rewrite (mulD_id d1 (muD d1)) by (vm_compute;reflexivity). rewrite mulD_id by (vm_compute;reflexivity). vm_compute. reflexivity. Qed.
Lemma pw_range : 140<=pw /\ pw+2<=baseW /\ 0<=pw<=P0.
Proof. unfold pw. change lin3ya0_width.wB with baseW. change P0 with 2048. lia. Qed.
(* row four starts with a number of more than pw bits *)
Lemma big3 : atleast (pw+1) (lamD 3).
Proof.
 pose proof pw_range as (R1 & R2 & R3). change P0 with 2048 in R3. pose proof (ld_next 2) as E. rewrite E,ld2. clear E. unfold nextD. cbv zeta.
 assert (W2:2<=baseW) by lia. set (s:=Z.min (baseW-1) 1180). assert (S0:s+1<=baseW) by (unfold s;lia). assert (S3:1<=pw+1) by lia. assert (S4:pw+1+1<=baseW) by lia. assert (S5:1<=s) by lia. assert (S1:599<=s) by (unfold s;lia). assert (S2:pw+1<=2*s) by (unfold s;lia).
 assert (O:pos (mulF d2 (muD d2)) /\ 2^1180<=fst (mulF d2 (muD d2))) by (split;[split|];vm_compute;discriminate). destruct O as (O & L).
 assert (H1:pos (mulD d2 (muD d2))) by exact (proj1 (dnW_shape baseW _ W2 O)).
 assert (H2:2^s<=fst (mulD d2 (muD d2))).
 { apply (keep_low pw R1 R2 _ s S5 S0 O). apply (Z.le_trans _ (2^1180));[apply Z.pow_le_mono_r;unfold s;lia|exact L]. }
 set (h:=mulD d2 (muD d2)) in *. clearbody h. destruct (mulF_pos h h H1 H1) as (O2 & _). unfold atleast. apply (keep_low pw R1 R2 _ (pw+1) S3 S4 O2).
 unfold mulF. cbn [fst snd]. apply (Z.le_trans _ (2^(s+s)));[apply Z.pow_le_mono_r;lia|]. rewrite Z.pow_add_r by lia. apply Z.mul_le_mono_nonneg;try exact H2;apply Z.pow_nonneg;lia.
Qed.
End Wide.
Definition okL (k:nat) (X:Z) : bool := (0<=?X) &&& posb (kU k 0) &&& posb (kL k 0).
Definition tabV (k:nat) (X:Z) (n:nat) : list lent := if wideB &&& okL k X then
 let p:=pw in ltab p (cutU p a1L) (cutU p m1L) (cutD p b1L) (cutD p n1L) (cutU p m2L) (cutD p n2L) k X n else nil.
Theorem tabV_good k X n j l : nth_error (tabV k X n) j=Some l -> good pw (direct k X j) l /\ 0<=X.
Proof.
 unfold tabV. destruct wideB eqn:W;[|destruct j;discriminate]. unfold wideB in W. apply Z.leb_le in W. change lin3ya0_width.wB with baseW in W.
 destruct (okL k X) eqn:O;[|destruct j;discriminate]. unfold okL in O. destruct (Z.leb_spec 0 X) as [X0|X0];[|discriminate O]. destruct (posb (kU k 0)) eqn:PU;[|discriminate O].
 destruct (pw_range W) as (R1 & R2 & R3). cbv zeta. intro H. split;[|exact X0].
 refine (ltab_good pw R1 R2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k X n j l X0 (posb_ok _ PU) (posb_ok _ O) H).
 - rewrite (lx1 W). exact (cutU_ok pw _ _ R3 A1L).
 - rewrite (lx1 W). exact (cutU_ok pw _ _ R3 M1L).
 - rewrite (ld1 W). exact (cutD_ok pw _ _ R3 B1L).
 - rewrite (ld1 W). exact (cutD_ok pw _ _ R3 N1L).
 - rewrite (lx2 W). exact (cutU_ok pw _ _ R3 M2L).
 - rewrite (ld2 W). exact (cutD_ok pw _ _ R3 N2L).
 - rewrite (ld1 W). unfold atleast. vm_compute. discriminate.
 - rewrite (ld2 W). unfold atleast. vm_compute. discriminate.
 - exact (big3 W).
Qed.
End WidthS.
