(* lin3ya2_wtab: THE TABLE OF ENTRIES IN LOGARITHMS (lin3xt5_tab.ltab) FOR ANY WIDTH of the base lin3ya0 and any precision p <= width-2.  Written by work/lin3ya2/mkw.py from lin3xt5_tab. *)
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require lin3w08_pow lin3w11_mass lin3xg8_pow lin3ya0_width lin3w48_fast lin3ya0_z_w48_fast.
From L3 Require Import lin3w48_pow lin3w48_c_w11_tests lin3w48_c_w12_level lin3w48_fast lin3xt5_log lin3xt5_row lin3ya0_z_w48_pow lin3ya0_z_w48_c_w11_tests lin3ya0_z_w48_fast lin3ya2_wlog lin3ya2_wrow.
Import ListNotations.
Local Open Scope Z_scope.
Definition atleast (s:Z) (f:fl) : Prop := 2^s<=fst f.   (* kept folded: lia would write the power out *)
Section Tab.
Context {wdt:lin3ya0_width.Width}.
Variable p : Z.
Hypothesis p_low0 : 140<=p.
Hypothesis p_high : p+2<=baseW.
Local Lemma p_low : 130<=p. Proof. lia. Qed.
Local Notation P := (2^p).
Local Notation Q := (2^(p-20)).
Local Notation E3 := (Er p 3).
Local Notation s0 := (p+1).
Local Notation up := (up p).
Local Notation dn := (dn p).
Local Notation loss := (loss p).
Local Notation up_mul := (up_mul p p_low p_high).
Local Notation dn_mul := (dn_mul p p_low p_high).
Local Notation good := (good p).
Lemma up_mx f a : up f a -> up (mxU f) (a+P*2).
Proof.
 intros (F & A). pose proof (up_nn p p_low f a (conj F A)) as A0. pose proof (P_nn p p_low) as PN. destruct F as (F1 & F2).
 assert (V:pos (mxU f) /\ val (mxU f)<=4*val f).
 { unfold mxU,lin3w08_pow.muU,val,pos. destruct (Z.eqb_spec (snd f) 0) as [Z0|Z0];cbn [fst snd].
   - rewrite Z0,Z.max_r by lia. change (2^0) with 1. lia.
   - pose proof (Z.pow_nonneg 2 (snd f) ltac:(lia)). split;[lia|]. nia. }
 destruct V as (O & V). split;[exact O|]. pose proof (val_pos _ O). pose proof (val_pos f (conj F1 F2)) as VF.
 apply (Z.le_trans _ ((4*val f)^P)). { apply Z.pow_le_mono_l. lia. }
 rewrite Z.pow_mul_l,(Z.add_comm a),(Z.mul_comm P),Z.pow_add_r by lia. change 4 with (2^2). rewrite <-Z.pow_mul_r by lia.
 apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;lia|exact A].
Qed.
Lemma dn_mu f b s : 1<=s -> atleast s f -> dn f b -> dn (muD f) (b+P*2-loss (s+1)).
Proof.
 intros S1' L ((F1 & F2) & B). unfold atleast in L. pose proof (P_nn p p_low) as PN.
 assert (N:0<2^s) by (apply Z.pow_pos_nonneg;lia). assert (VV:0<2^snd f) by (apply Z.pow_pos_nonneg;lia).
 assert (N2':2<=2^s) by (change 2 with (2^1) at 1;apply Z.pow_le_mono_r;lia).
 assert (EM:muD f=(4*fst f-3,snd f)). { unfold muD. rewrite (proj2 (Z.leb_le 3 (4*fst f))) by lia. reflexivity. }
 rewrite EM. assert (G:dn (4*fst f,snd f) (b+P*2)).
 { split;[split;cbn [fst snd];lia|]. unfold val in *. cbn [fst snd]. rewrite <-Z.mul_assoc,Z.pow_mul_l. change (4^P) with ((2^2)^P). rewrite <-Z.pow_mul_r by lia.
   apply (Z.le_trans _ (2^(2*P)*2^Z.max 0 b));[rewrite <-Z.pow_add_r by lia;apply Z.pow_le_mono_r;lia|]. apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;lia|exact B]. }
 refine (dn_ratio p p_low (s+1) _ _ _ ltac:(lia) G _ _);[split;cbn [fst snd];lia|]. replace (s+1-1) with s by lia. unfold val. cbn [fst snd].
 set (v:=2^snd f) in *. set (n:=2^s) in *. set (m:=fst f) in *. clearbody v n m.
 replace (4*m*v*(n-1)) with (v*(4*m*n-4*m)) by ring. replace ((4*m-3)*v*n) with (v*(4*m*n-3*n)) by ring. apply Z.mul_le_mono_nonneg_l;lia.
Qed.
Lemma dn_dec f b s : 1<=s -> atleast s f -> dn f b -> dn (decD f) (b-loss (s+1)).
Proof.
 intros S1' L D. unfold atleast in L. pose proof D as ((F1 & F2) & B).
 assert (N2':2<=2^s) by (change 2 with (2^1) at 1;apply Z.pow_le_mono_r;lia). assert (VV:0<2^snd f) by (apply Z.pow_pos_nonneg;lia).
 refine (dn_ratio p p_low (s+1) _ _ _ ltac:(lia) D _ _);[unfold decD;split;cbn [fst snd];lia|]. replace (s+1-1) with s by lia. unfold decD,val. cbn [fst snd]. rewrite Z.max_r by lia.
 set (v:=2^snd f) in *. set (n:=2^s) in *. set (m:=fst f) in *. clearbody v n m.
 replace (m*v*(n-1)) with (v*(m*n-m)) by ring. replace ((m-1)*v*n) with (v*(m*n-n)) by ring. apply Z.mul_le_mono_nonneg_l;lia.
Qed.
Lemma keep_low f s : 1<=s -> s+1<=baseW -> pos f -> 2^s<=fst f -> 2^s<=fst (dnW baseW f).
Proof.
 intros S1' W O L. assert (W2:2<=baseW) by lia. destruct (dnW_shape baseW f W2 O) as (_ & _ & _ & Z0). destruct (Z.le_gt_cases (2^baseW) (fst f)) as [G|G].
 - apply (Z.le_trans _ (2^(baseW-1)));[apply Z.pow_le_mono_r;lia|exact (Z0 G)].
 - unfold dnW. replace (cutW baseW (fst f)) with 0;[exact L|]. unfold cutW. destruct O as (O1 & _). assert (Z.log2 (fst f)<baseW) by (apply Z.log2_lt_pow2;lia). lia.
Qed.
Lemma big_gen s f : 2<=s -> s+1<=baseW -> 0<=snd f -> atleast s f -> atleast s (nextD f).
Proof.
 unfold atleast. intros S2' EW F2 L.
 assert (N:4<=2^s) by (change 4 with (2^2);apply Z.pow_le_mono_r;lia).
 assert (O:pos f) by (split;lia).
 assert (OM:pos (muD f) /\ 2<=fst (muD f)). { unfold muD. rewrite (proj2 (Z.leb_le 3 (4*fst f))) by lia. unfold pos. cbn [fst snd]. lia. } destruct OM as (OM & TM).
 assert (W:2<=baseW) by lia.
 assert (K:forall g h,pos g -> pos h -> 2^s<=fst g -> 2<=fst h -> pos (mulD g h) /\ 2^s<=fst (mulD g h)).
 { intros g h G H LG LH. destruct (mulF_pos g h G H) as (O2 & _). destruct (dnW_shape baseW _ W O2) as (O3 & _). split;[exact O3|]. apply (keep_low _ s ltac:(lia) EW O2).
   unfold mulF. cbn [fst snd]. clear - LG LH N. set (n:=2^s) in *. clearbody n. nia. }
 unfold nextD. cbv zeta. destruct (K f (muD f) O OM L TM) as (H1 & H2). exact (proj2 (K _ _ H1 H1 H2 ltac:(lia))).
Qed.
Lemma big_next f : 0<=snd f -> atleast s0 f -> atleast s0 (nextD f).
Proof. apply big_gen;lia. Qed.
Definition mk (j:nat) (X a m b n d ku kl:Z) : lent :=
 {| lMU:=m; lLU:=a; lMD:=n; lLD:=b; lKU:=ku; lKL:=kl; lTD:=b-d+P*(36+16*Z.of_nat j)-1+P*X-1; lTU:=a+P*(36+16*Z.of_nat j)+1+P*X+1 |}.
Lemma mk_good k X j a m b n d ku kl : 0<=X -> up (lxU (S j)) a -> up (mxU (lxU (S j))) m -> dn (lamD (S j)) b -> dn (muD (lamD (S j))) n -> dn (decD (lamD (S j))) (b-d) ->
 up (kU k j) ku -> dn (kL k j) kl -> good (direct k X j) (mk j X a m b n d ku kl).
Proof.
 intros X0 A M B N D KU KL. unfold lin3xt5_row.good,direct,entOf,mk. cbn [eMU eLU eMD eLD eKU eKL eTD eTU lMU lLU lMD lLD lKU lKL lTD lTU].
 pose proof (two_nn p p_low0 X X0) as (XU & XD). pose proof (two_nn p p_low0 (36+16*Z.of_nat j) ltac:(lia)) as (JU & JD).
 split;[exact M|]. split;[exact A|]. split;[exact N|]. split;[exact B|]. split;[exact KU|]. split;[exact KL|]. split.
 - exact (dn_mul _ _ _ _ (dn_mul _ _ _ _ D JD) XD).
 - exact (up_mul _ _ _ _ (up_mul _ _ _ _ A JU) XU).
Qed.
Definition kuN (a ku:Z) : Z := P*34+(15*a+E3)+1+ku+1.
Definition klN (b kl:Z) : Z := c1022*Q+(15*b-E3)-1+kl-1.
Definition aN (a m:Z) : Z := 2*(a+m+1)+1.
Definition bN (b n:Z) : Z := 2*(b+n-1)-1.
Lemma ku_ok k j a ku : up (lxU (S j)) a -> up (kU k j) ku -> up (kU k (S j)) (kuN a ku).
Proof.
 intros A K. pose proof p_low as PL. change (kU k (S j)) with (mulU (mulU (1,34) (powU (lxU (S j)) 15)) (kU k j)).
 refine (up_mul _ _ _ _ (up_mul _ _ _ _ (proj1 (two_nn p p_low0 34 ltac:(lia))) (up_pow p p_low _ _ 15 3 _ A)) K). change (Z.log2 15) with 3. lia.
Qed.
Lemma kl_ok k j b kl : dn (lamD (S j)) b -> dn (kL k j) kl -> dn (kL k (S j)) (klN b kl).
Proof.
 intros A K. pose proof p_low as PL. change (kL k (S j)) with (mulD (mulD (1022,24) (powD (lamD (S j)) 15)) (kL k j)).
 refine (dn_mul _ _ _ _ (dn_mul _ _ _ _ (dn_small p p_low0 (1022,24) c1022 _ _) (dn_pow p p_low _ _ 15 3 _ A)) K);[split;cbn [fst snd];lia|vm_compute;reflexivity|change (Z.log2 15) with 3;lia].
Qed.
Lemma a_ok j a m : up (lxU (S j)) a -> up (mxU (lxU (S j))) m -> up (lxU (S (S j))) (aN a m).
Proof.
 intros A M. change (lxU (S (S j))) with (let h:=mulU (lxU (S j)) (mxU (lxU (S j))) in mulU h h). cbv zeta. pose proof (up_mul _ _ _ _ A M) as H.
 refine (up_mono p p_low _ _ _ (up_mul _ _ _ _ H H) _). unfold aN. lia.
Qed.
Lemma b_ok j b n : dn (lamD (S j)) b -> dn (muD (lamD (S j))) n -> dn (lamD (S (S j))) (bN b n).
Proof.
 intros A M. change (lamD (S (S j))) with (let h:=mulD (lamD (S j)) (muD (lamD (S j))) in mulD h h). cbv zeta. pose proof (dn_mul _ _ _ _ A M) as H.
 refine (dn_mono p p_low _ _ _ (dn_mul _ _ _ _ H H) _). unfold bN. lia.
Qed.
Fixpoint tail (X:Z) (n j:nat) (a b ku kl:Z) : list lent := match n with O => nil
 | S n' => let m:=a+P*2 in let v:=b+P*2-1 in mk j X a m b v 1 ku kl::tail X n' (S j) (aN a m) (bN b v) (kuN a ku) (klN b kl) end.
Definition inv (k j:nat) (a b ku kl:Z) : Prop := up (lxU (S j)) a /\ dn (lamD (S j)) b /\ atleast s0 (lamD (S j)) /\ up (kU k j) ku /\ dn (kL k j) kl.
Lemma loss1 : loss (s0+1)=1. Proof. apply loss_big;lia. Qed.
Lemma tail_good k X (X0:0<=X) n : forall j a b ku kl i l,inv k j a b ku kl -> nth_error (tail X n j a b ku kl) i=Some l -> good (direct k X (j+i)) l.
Proof.
 induction n as [|n IH];intros j a b ku kl i l (A & B & T & KU & KL) H;[destruct i;discriminate H|]. cbn [tail] in H. cbv zeta in H.
 pose proof (up_mx _ _ A) as M. pose proof (dn_mu _ _ s0 ltac:(lia) T B) as N. pose proof (dn_dec _ _ s0 ltac:(lia) T B) as D. rewrite loss1 in N,D.
 destruct i as [|i].
 - injection H as <-. rewrite Nat.add_0_r. exact (mk_good _ _ _ _ _ _ _ _ _ _ X0 A M B N D KU KL).
 - rewrite Nat.add_succ_r. refine (IH (S j) _ _ _ _ i l _ H). split;[exact (a_ok _ _ _ A M)|]. split;[exact (b_ok _ _ _ B N)|].
   split;[exact (big_next _ (proj2 (proj1 B)) T)|]. split;[exact (ku_ok _ _ _ _ A KU)|exact (kl_ok _ _ _ _ B KL)].
Qed.
Variables (a1 m1 b1 n1 m2 n2 : Z).
Definition a2 : Z := aN a1 m1.
Definition b2 : Z := bN b1 n1.
Definition ltab (k:nat) (X:Z) (n:nat) : list lent :=
 let ku0:=cU (kU k 0)*Q in let kl0:=cD (kL k 0)*Q in let ku1:=kuN a1 ku0 in let kl1:=klN b1 kl0 in
 mk 0 X a1 m1 b1 n1 (loss (147+1)) ku0 kl0::mk 1 X a2 m2 b2 n2 (loss (594+1)) ku1 kl1::tail X n 2 (aN a2 m2) (bN b2 n2) (kuN a2 ku1) (klN b2 kl1).
Definition posb (f:fl) : bool := (1<=?fst f) &&& (0<=?snd f).
Lemma posb_ok f : posb f=true -> pos f.
Proof. unfold posb. intro H. destruct (Z.leb_spec 1 (fst f)) as [A|A];[|discriminate]. apply Z.leb_le in H. exact (conj A H). Qed.
(* the three bases *)
Hypothesis A1 : up (lxU 1) a1.
Hypothesis M1 : up (mxU (lxU 1)) m1.
Hypothesis B1 : dn (lamD 1) b1.
Hypothesis N1 : dn (muD (lamD 1)) n1.
Hypothesis M2 : up (mxU (lxU 2)) m2.
Hypothesis N2 : dn (muD (lamD 2)) n2.
Hypothesis S1 : atleast 147 (lamD 1).
Hypothesis S2 : atleast 594 (lamD 2).
Hypothesis S3 : atleast s0 (lamD 3).
Lemma nth_zero {A} (a:A) t l : nth_error (a::t) 0=Some l -> a=l. Proof. cbn. intro H. injection H as H. exact H. Qed.
Lemma nth_succ {A} (a:A) t i : nth_error (a::t) (S i)=nth_error t i. Proof. reflexivity. Qed.
Theorem ltab_good k X n j l : 0<=X -> pos (kU k 0) -> pos (kL k 0) -> nth_error (ltab k X n) j=Some l -> good (direct k X j) l.
Proof.
 intros X0 PU PL H. unfold ltab in H. cbv zeta in H.
 pose proof (up_small p p_low0 _ _ PU eq_refl) as KU0. pose proof (dn_small p p_low0 _ _ PL eq_refl) as KL0.
 pose proof (ku_ok k 0 _ _ A1 KU0) as KU1. pose proof (kl_ok k 0 _ _ B1 KL0) as KL1. pose proof (a_ok 0 _ _ A1 M1) as A2. pose proof (b_ok 0 _ _ B1 N1) as B2. fold a2 in A2. fold b2 in B2.
 destruct j as [|[|j]].
 - apply nth_zero in H. rewrite <-H. refine (mk_good _ _ _ _ _ _ _ _ _ _ X0 A1 M1 B1 N1 (dn_dec _ _ 147 ltac:(clear;lia) S1 B1) KU0 KL0).
 - rewrite nth_succ in H. apply nth_zero in H. rewrite <-H. refine (mk_good _ _ _ _ _ _ _ _ _ _ X0 A2 M2 B2 N2 (dn_dec _ _ 594 ltac:(clear;lia) S2 B2) KU1 KL1).
 - rewrite !nth_succ in H. refine (tail_good k X X0 n 2 _ _ _ _ j l _ H). split;[exact (a_ok 1 _ _ A2 M2)|]. split;[exact (b_ok 1 _ _ B2 N2)|]. split;[exact S3|].
   split;[exact (ku_ok k 1 _ _ A2 KU1)|exact (kl_ok k 1 _ _ B2 KL1)].
Qed.
End Tab.
