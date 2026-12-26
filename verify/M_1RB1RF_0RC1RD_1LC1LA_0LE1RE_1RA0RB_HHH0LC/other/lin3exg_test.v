From L3 Require lin3w02_s16gen lin3e699_pin lin3ex7_levels lin3exg_edge lin3exg_class lin3exf_size lin3exf_root lin3exf_reg lin3exf_stopx lin3exd_stop lin3ex7_all lin3ex7_pow lin3ex7_exact lin3ex7_tests lin3ex7_c_w48_fast lin3ex7_c_w11_tests lin3ex7_c_y03_num lin3w08_pow lin3y03_num lin3w13_rootg lin3e27_geo lin3e83_law lin3e671_law lin3e697_power.
From Coq Require Import Arith ZArith NArith Lia.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
(* lin3exg_test (exploration).  A ROOT TEST WITH NO LOSS OF ITS OWN.
     rootTx k r C      : boolean, any width; compares with the exact edges of lin3exg_class
     rootTx_sound      : rootTx k r C = true -> rootDate k = C /\ rootP k r         (the conclusion of lin3ex7_c_y03_num.root_ok)
     rootTx_iff        : without rounding, rootTx k r C = true <-> rootDate k = C /\ rootP k r
     root_halfx        : without rounding, (exists r C, rootTx k r C = true) <-> ~ rootNoLaw k   (two intervals, E1 and O2)
     nolaw_old         : rootNoLaw k -> lin3exf_root.rootGapAt k, so the old theorems on rootGapAt apply;  levelX_nolaw for regular levels
     halves            : stop and root together: both sharp tests pass for some turn and date  <->  ~ gapAtx k /\ ~ rootNoLaw k *)
Notation pK := lin3e83_law.pK.
Notation Yq := lin3e83_law.Yq.
Notation lam1 := 68317413375.
Notation lam2 := lin3e27_geo.lam2.
Notation mu := (lin3e27_geo.muL lin3e27_geo.lam2).
Notation paired := lin3e697_power.paired.
Notation XR := lin3exf_root.XR.
Notation Ex := lin3exg_edge.Ex.
Notation mid := lin3exf_root.mid.
Notation top := lin3exf_root.top.
Notation rootP := lin3ex7_c_y03_num.rootP.
Notation rootDate := lin3e671_law.rootDate.
Local Opaque lin3e671_law.rootDate Z.pow.
Section Test.
Context {w:lin3ex7_pow.Width}.
Import lin3ex7_c_y03_num.
(* leX: d c X <= n lam1 2^32 A      geX: the converse *)
Definition leX (k:nat) (C c n:Z) : bool := lin3ex7_c_w48_fast.leZ (pairU (C/2) (c*Ex*Yq k 20 5)) (powD2 k (n*(lam1*2^32))).
Definition geX (k:nat) (C c n:Z) : bool := lin3ex7_c_w48_fast.leZ (powU2 k (n*(lam1*2^32))) (pairD (C/2) (c*Ex*Yq k 20 5)).
Definition dateX (k:nat) (C:Z) : bool := if Z.even C then geX k C 4 1 && leX k C 4 lam2 else leX k C 4 1 && geX k C (4*mu) 1.
Definition fstX (k:nat) (C:Z) : bool := geX k C (3*mid (Z.even C)) 32 || (negb (Z.even C) && geX k C (mid (Z.even C)) 8).
Definition classX (k:nat) (r:rootKind) (C:Z) : bool := let ev:=Z.even C in match r with
 | lin3y03_num.First | lin3y03_num.FirstOdd => fstX k C
 | lin3y03_num.Extra => (negb ev && leX k C (mid ev) 8) && geX k C (3*top ev) 32
 | lin3y03_num.Void => ev && leX k C (top ev) 8
 | lin3y03_num.Low => negb ev && leX k C (15*top ev) 28
 | lin3y03_num.Mid => geX k C (15*top ev) 28 && leX k C (top ev) 2
 | lin3y03_num.High => geX k C (top ev) 2 && leX k C (top ev) 4 end.
Definition rootTx (k:nat) (r:rootKind) (C:Z) : bool := (4<=?C) && (dateX k C && classX k r C).
End Test.
Lemma ex_pos : 0<Ex. Proof. reflexivity. Qed.
Lemma lv_nn : 0<lam1*2^32. Proof. reflexivity. Qed.
Section Snd.
Context {w:lin3ex7_pow.Width}.
Import lin3ex7_c_y03_num.
Variables (k:nat) (C:Z).
Hypotheses (K:(7<=k)%nat) (C4:4<=C).
Local Notation X := (XR k (C/2)).
Lemma cf_nn c : 0<=c -> 0<=c*Ex*Yq k 20 5.
Proof. intro H. pose proof (lin3w13_rootg.yq_pos k K). pose proof ex_pos. apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg;lia|lia]. Qed.
Lemma le_snd c n : 0<=c -> 0<=n -> leX k C c n=true -> c*Ex*X<=n*(lam1*2^32*2^pK k).
Proof.
 intros Cn Nn H. pose proof (lin3exf_root.half2 k C K C4) as H2. pose proof lv_nn.
 apply (leZ_bounds _ _ _ _ (pairU_ok (C/2) _ ltac:(lia) (cf_nn c Cn)) (powD2_ok k (n*(lam1*2^32)) ltac:(apply Z.mul_nonneg_nonneg;lia))) in H.
 unfold lin3exf_root.XR. set (Q:=paired^(C/2)) in *. replace (c*Ex*(Q*Yq k 20 5)) with (Q*(c*Ex*Yq k 20 5)) by ring. replace (n*(lam1*2^32*2^pK k)) with (n*(lam1*2^32)*2^pK k) by ring. exact H.
Qed.
Lemma ge_snd c n : 0<=c -> 0<=n -> geX k C c n=true -> n*(lam1*2^32*2^pK k)<=c*Ex*X.
Proof.
 intros Cn Nn H. pose proof (lin3exf_root.half2 k C K C4) as H2. pose proof lv_nn.
 apply (leZ_bounds _ _ _ _ (powU2_ok k (n*(lam1*2^32)) ltac:(apply Z.mul_nonneg_nonneg;lia)) (pairD_ok (C/2) _ ltac:(lia) (cf_nn c Cn))) in H.
 unfold lin3exf_root.XR. set (Q:=paired^(C/2)) in *. replace (c*Ex*(Q*Yq k 20 5)) with (Q*(c*Ex*Yq k 20 5)) by ring. replace (n*(lam1*2^32*2^pK k)) with (n*(lam1*2^32)*2^pK k) by ring. exact H.
Qed.
End Snd.
Section Exa.
Variables (S0:Z) (S1:(S0<=?1073741808)=true).
Local Notation ex := (lin3ex7_exact.ex S0 S1).
Import lin3ex7_c_y03_num.
Variables (k:nat) (C:Z).
Hypotheses (K:(7<=k)%nat) (C4:4<=C).
Local Notation X := (XR k (C/2)).
Lemma le_iff c n : 0<=c -> 0<=n -> (@leX ex k C c n=true <-> c*Ex*X<=n*(lam1*2^32*2^pK k)).
Proof.
 intros Cn Nn. split;[exact (le_snd k C K C4 c n Cn Nn)|]. intro H. pose proof (lin3exf_root.half2 k C K C4) as H2. pose proof lv_nn.
 pose proof (cf_nn k K c Cn) as Mn. assert (Fn:0<=n*(lam1*2^32)) by (apply Z.mul_nonneg_nonneg;lia).
 assert (H':paired^(C/2)*(c*Ex*Yq k 20 5)<=n*(lam1*2^32)*2^scaleT k).
 { rewrite <-scale_ok. unfold lin3exf_root.XR in H. set (Q:=paired^(C/2)) in *. replace (Q*(c*Ex*Yq k 20 5)) with (c*Ex*(Q*Yq k 20 5)) by ring. replace (n*(lam1*2^32)*2^pK k) with (n*(lam1*2^32*2^pK k)) by ring. exact H. }
 unfold leX. rewrite lin3ex7_c_w48_fast.leZ_eq. refine (lin3ex7_tests.le_ex_b S0 S1 _ _ _ _ _ _ H').
 - apply lin3ex7_tests.mulU_lb;[apply lin3ex7_tests.zpU_lb;[lia|apply lin3ex7_tests.const_lb;exact pair_nn]|apply lin3ex7_tests.const_lb;exact Mn].
 - exact (lin3ex7_tests.mulD_ub S0 S1 _ _ _ _ Fn (Z.pow_nonneg 2 _ ltac:(discriminate)) (lin3ex7_tests.const_ub S0 S1 _ Fn) (lin3w08_pow.UB_two _ (scale_nn k))).
Qed.
Lemma ge_iff c n : 0<=c -> 0<=n -> (@geX ex k C c n=true <-> n*(lam1*2^32*2^pK k)<=c*Ex*X).
Proof.
 intros Cn Nn. split;[exact (ge_snd k C K C4 c n Cn Nn)|]. intro H. pose proof (lin3exf_root.half2 k C K C4) as H2. pose proof lv_nn.
 pose proof (cf_nn k K c Cn) as Mn. assert (Fn:0<=n*(lam1*2^32)) by (apply Z.mul_nonneg_nonneg;lia).
 assert (H':n*(lam1*2^32)*2^scaleT k<=paired^(C/2)*(c*Ex*Yq k 20 5)).
 { rewrite <-scale_ok. unfold lin3exf_root.XR in H. set (Q:=paired^(C/2)) in *. replace (Q*(c*Ex*Yq k 20 5)) with (c*Ex*(Q*Yq k 20 5)) by ring. replace (n*(lam1*2^32)*2^pK k) with (n*(lam1*2^32*2^pK k)) by ring. exact H. }
 unfold geX. rewrite lin3ex7_c_w48_fast.leZ_eq. refine (lin3ex7_tests.le_ex_b S0 S1 _ _ _ _ _ _ H').
 - exact (lin3ex7_tests.mulU_lb S0 S1 _ _ _ _ (lin3ex7_tests.const_lb S0 S1 _ Fn) (lin3w08_pow.LB_two _ (scale_nn k))).
 - apply lin3ex7_tests.mulD_ub;[exact (pn_nn _)|exact Mn| |apply lin3ex7_tests.const_ub;exact Mn].
   apply lin3ex7_tests.zpD_ub;[exact pair_nn|lia|apply lin3ex7_tests.const_ub;exact pair_nn].
Qed.
End Exa.

(* a passed >= is a strict >: the two sides are never equal *)
Lemma strict k a c n : (7<=k)%nat -> 0<=a -> 0<c -> 1<=n<=2000 -> 16*a+18<=pK k -> n*(lam1*2^32*2^pK k)<=c*Ex*XR k a -> n*(lam1*2^32*2^pK k)<c*Ex*XR k a.
Proof.
 intros K A Cp N R H. pose proof (lin3exg_edge.split_gap k a c 1 n K A Cp ltac:(lia) N R) as G.
 assert (0<2^(16*a+50)) by (apply Z.pow_pos_nonneg;lia). replace (1*c*Ex*XR k a) with (c*Ex*XR k a) in G by ring. replace (n*lam1*2^32*2^pK k) with (n*(lam1*2^32*2^pK k)) in G by ring. lia.
Qed.
(* the exponent bound from the weak window *)
Lemma weak_range k a : (7<=k)%nat -> 0<=a -> 4*Ex*XR k a<=lam2*(lam1*2^32*2^pK k) -> 0<=a -> 73*a<=104+pK k.
Proof.
 intros K A H _. pose proof (lin3exf_size.p_big k K) as Pb. pose proof (lin3w13_rootg.yq_pos k K) as Y. unfold lin3exf_root.XR in H.
 assert (Pl:2^(73*a)<=paired^a) by (rewrite Z.pow_mul_r by lia;apply Z.pow_le_mono_l;vm_compute;split;discriminate).
 assert (P0:0<2^(73*a)) by (apply Z.pow_pos_nonneg;lia). assert (Ap:0<2^pK k) by (apply Z.pow_pos_nonneg;lia).
 assert (Go:2^(73*a)<=2^(104+pK k)).
 { rewrite Z.pow_add_r by lia. set (Q:=paired^a) in *. set (y:=Yq k 20 5) in *. pose proof ex_pos as E.
   assert (Qy:Q<=Q*y) by (rewrite <-(Z.mul_1_r Q) at 1;apply Z.mul_le_mono_nonneg_l;lia).
   assert (S1:Q<=4*Ex*(Q*y)) by (assert (1*(Q*y)<=4*Ex*(Q*y)) by (apply Z.mul_le_mono_nonneg_r;lia);lia). assert (C:lam2*(lam1*2^32)<=2^104) by (vm_compute;discriminate).
   assert (S2:lam2*(lam1*2^32)*2^pK k<=2^104*2^pK k) by (apply Z.mul_le_mono_nonneg_r;lia). lia. }
 apply Z.pow_le_mono_r_iff in Go;lia.
Qed.
Definition dateW (ev:bool) (A X:Z) : Prop := if ev then 1*(lam1*2^32*A)<=4*Ex*X /\ 4*Ex*X<=lam2*(lam1*2^32*A) else 4*Ex*X<=1*(lam1*2^32*A) /\ 1*(lam1*2^32*A)<=4*mu*Ex*X.
Definition classW (ev:bool) (r:lin3y03_num.rootKind) (A X:Z) : Prop := let V:=lam1*2^32*A in match r with
 | lin3y03_num.First | lin3y03_num.FirstOdd => 32*V<=3*mid ev*Ex*X \/ (ev=false /\ 8*V<=mid ev*Ex*X)
 | lin3y03_num.Extra => (ev=false /\ mid ev*Ex*X<=8*V) /\ 32*V<=3*top ev*Ex*X
 | lin3y03_num.Void => ev=true /\ top ev*Ex*X<=8*V
 | lin3y03_num.Low => ev=false /\ 15*top ev*Ex*X<=28*V
 | lin3y03_num.Mid => 28*V<=15*top ev*Ex*X /\ top ev*Ex*X<=2*V
 | lin3y03_num.High => 2*V<=top ev*Ex*X /\ top ev*Ex*X<=4*V end.
Lemma date_strict k a ev : (7<=k)%nat -> 2<=a -> (dateW ev (2^pK k) (XR k a) <-> lin3exg_class.rwinx ev (2^pK k) (XR k a)).
Proof.
 intros K A. unfold dateW,lin3exg_class.rwinx. rewrite Z.mul_1_l. split.
 - intro H. pose proof (lin3exf_root.xr_pos k a K ltac:(lia)) as Xp. pose proof ex_pos as E. assert (Up:0<Ex*XR k a) by (apply Z.mul_pos_pos;assumption).
   assert (0<2^pK k) as Ap by (apply Z.pow_pos_nonneg;[lia|pose proof (lin3exf_size.p_big k K);lia]).
   assert (R:16*a+18<=pK k).
   { assert (Hw:4*Ex*XR k a<=lam2*(lam1*2^32*2^pK k)) by (destruct ev;[exact (proj2 H)|change lam2 with 68317413376;lia]).
     pose proof (weak_range k a K ltac:(lia) Hw ltac:(lia)). pose proof (lin3exf_size.p_big k K). lia. }
   destruct ev;destruct H as (H1 & H2);split;try assumption.
   + pose proof (strict k a 4 1 K ltac:(lia) ltac:(lia) ltac:(lia) R ltac:(lia)). lia.
   + pose proof (strict k a (4*mu) 1 K ltac:(lia) ltac:(reflexivity) ltac:(lia) R ltac:(lia)). lia.
 - destruct ev;lia.
Qed.
Lemma mt_pos ev : 0<mid ev /\ 0<top ev. Proof. destruct ev;split;reflexivity. Qed.
Lemma class_strict k a ev r : (7<=k)%nat -> 2<=a -> 16*a+18<=pK k -> (classW ev r (2^pK k) (XR k a) <-> lin3exg_class.rcellx ev r (2^pK k) (XR k a)).
Proof.
 intros K A R. destruct (mt_pos ev) as (Mp & Tp). cbv zeta.
 pose proof (strict k a (3*mid ev) 32 K ltac:(lia) ltac:(lia) ltac:(lia) R) as M32. pose proof (strict k a (mid ev) 8 K ltac:(lia) ltac:(lia) ltac:(lia) R) as M8.
 pose proof (strict k a (3*top ev) 32 K ltac:(lia) ltac:(lia) ltac:(lia) R) as T32. pose proof (strict k a (15*top ev) 28 K ltac:(lia) ltac:(lia) ltac:(lia) R) as T28.
 pose proof (strict k a (top ev) 2 K ltac:(lia) ltac:(lia) ltac:(lia) R) as T2.
 assert (Vp:0<lam1*2^32*2^pK k) by (apply Z.mul_pos_pos;[reflexivity|apply Z.pow_pos_nonneg;[lia|pose proof (lin3exf_size.p_big k K);lia]]).
 unfold classW,lin3exg_class.rcellx,lin3exg_class.fstx. cbv zeta. set (V:=lam1*2^32*2^pK k) in *. clearbody V.
 replace (3*mid ev*Ex*XR k a) with (3*(mid ev*Ex*XR k a)) in * by ring. replace (3*top ev*Ex*XR k a) with (3*(top ev*Ex*XR k a)) in * by ring. replace (15*top ev*Ex*XR k a) with (15*(top ev*Ex*XR k a)) in * by ring.
 assert (Et:ev=true -> mid ev*Ex*XR k a=top ev*Ex*XR k a) by (intros ->;reflexivity).
 set (m:=mid ev*Ex*XR k a) in *. set (t:=top ev*Ex*XR k a) in *. clearbody m t.
 destruct r,ev;intuition (try discriminate;try lia).
Qed.
Lemma tx_cell (w:lin3ex7_pow.Width) k r C : (7<=k)%nat -> @rootTx w k r C=true -> 4<=C /\ dateW (Z.even C) (2^pK k) (XR k (C/2)) /\ classW (Z.even C) r (2^pK k) (XR k (C/2)).
Proof.
 intros K H. unfold rootTx in H. apply andb_prop in H. destruct H as (C4 & H). apply Z.leb_le in C4. apply andb_prop in H. destruct H as (H1 & H2). split;[exact C4|].
 assert (M0:0<=mu) by (vm_compute;discriminate). assert (L0:0<=lam2) by (vm_compute;discriminate). destruct (mt_pos (Z.even C)) as (Mp & Tp). split.
 - unfold dateX in H1. unfold dateW. destruct (Z.even C);apply andb_prop in H1;destruct H1 as (A & B);
   first [apply (ge_snd k C K C4) in A;[|lia|lia]|apply (le_snd k C K C4) in A;[|lia|lia]];first [apply (ge_snd k C K C4) in B;[|lia|lia]|apply (le_snd k C K C4) in B;[|lia|lia]];split;assumption.
 - unfold classX,fstX in H2. cbv zeta in H2. unfold classW. cbv zeta. destruct r.
   1,2:apply Bool.orb_prop in H2;destruct H2 as [B|B];[left;apply (ge_snd k C K C4) in B;[exact B|lia|lia]|right;apply andb_prop in B;destruct B as (E & B);apply (ge_snd k C K C4) in B;[|lia|lia];split;[apply Bool.negb_true_iff;exact E|exact B]].
   all:apply andb_prop in H2;destruct H2 as (A & B).
   + apply andb_prop in A. destruct A as (E & A). apply (le_snd k C K C4) in A;[|lia|lia]. apply (ge_snd k C K C4) in B;[|lia|lia]. split;[split;[apply Bool.negb_true_iff;exact E|exact A]|exact B].
   + apply (le_snd k C K C4) in B;[|lia|lia]. split;[exact A|exact B].
   + apply (le_snd k C K C4) in B;[|lia|lia]. split;[apply Bool.negb_true_iff;exact A|exact B].
   + apply (ge_snd k C K C4) in A;[|lia|lia]. apply (le_snd k C K C4) in B;[|lia|lia]. split;assumption.
   + apply (ge_snd k C K C4) in A;[|lia|lia]. apply (le_snd k C K C4) in B;[|lia|lia]. split;assumption.
Qed.
Lemma cell_tx S0 S1 k r C : (7<=k)%nat -> 4<=C -> dateW (Z.even C) (2^pK k) (XR k (C/2)) -> classW (Z.even C) r (2^pK k) (XR k (C/2)) -> @rootTx (lin3ex7_exact.ex S0 S1) k r C=true.
Proof.
 intros K C4 D H. unfold rootTx. rewrite (proj2 (Z.leb_le _ _) C4). cbn [andb].
 assert (M0:0<=mu) by (vm_compute;discriminate). assert (L0:0<=lam2) by (vm_compute;discriminate). destruct (mt_pos (Z.even C)) as (Mp & Tp).
 apply andb_true_intro. split.
 - unfold dateX. unfold dateW in D. destruct (Z.even C);destruct D as (A & B);apply andb_true_intro;split;first [apply (ge_iff S0 S1 k C K C4);[lia|lia|assumption]|apply (le_iff S0 S1 k C K C4);[lia|lia|assumption]].
 - unfold classX,fstX. cbv zeta. unfold classW in H. cbv zeta in H. destruct r.
   1,2:apply Bool.orb_true_iff;destruct H as [B|(E & B)];[left;apply (ge_iff S0 S1 k C K C4);[lia|lia|exact B]|right;apply andb_true_intro;split;[rewrite E;reflexivity|apply (ge_iff S0 S1 k C K C4);[lia|lia|exact B]]].
   all:destruct H as (A & B);apply andb_true_intro;split.
   + destruct A as (E & A). apply andb_true_intro. split;[rewrite E;reflexivity|apply (le_iff S0 S1 k C K C4);[lia|lia|exact A]].
   + apply (ge_iff S0 S1 k C K C4);[lia|lia|exact B].
   + exact A.
   + apply (le_iff S0 S1 k C K C4);[lia|lia|exact B].
   + rewrite A. reflexivity.
   + apply (le_iff S0 S1 k C K C4);[lia|lia|exact B].
   + apply (ge_iff S0 S1 k C K C4);[lia|lia|exact A].
   + apply (le_iff S0 S1 k C K C4);[lia|lia|exact B].
   + apply (ge_iff S0 S1 k C K C4);[lia|lia|exact A].
   + apply (le_iff S0 S1 k C K C4);[lia|lia|exact B].
Qed.
Lemma half_split C : 4<=C -> C=2*(C/2)+(if Z.even C then 0 else 1).
Proof. intro H. exact (lin3ex7_c_y03_num.split_c C). Qed.
Theorem rootTx_sound (w:lin3ex7_pow.Width) k r C : (7<=k)%nat -> @rootTx w k r C=true -> Z.of_nat (rootDate k)=C /\ rootP k r.
Proof.
 intros K H. apply (tx_cell w k r C K) in H. destruct H as (C4 & D & H). pose proof (lin3exf_root.half2 k C K C4) as H2.
 apply (date_strict k (C/2) (Z.even C) K H2) in D. pose proof (lin3exg_class.a_range k (C/2) (Z.even C) K ltac:(lia) D) as (_ & R).
 apply (class_strict k (C/2) (Z.even C) r K H2 R) in H. split.
 - rewrite (lin3exg_class.date_of_window k (C/2) (Z.even C) K ltac:(lia) D). rewrite <-(half_split C C4). apply Z2Nat.id. lia.
 - exact (proj2 (lin3exg_class.class_at k (C/2) (Z.even C) K ltac:(lia) D r) H).
Qed.
Theorem rootTx_iff S0 S1 k r C : (7<=k)%nat -> (@rootTx (lin3ex7_exact.ex S0 S1) k r C=true <-> Z.of_nat (rootDate k)=C /\ rootP k r).
Proof.
 intro K. split;[exact (rootTx_sound _ k r C K)|]. intros (E & P). destruct (lin3exg_class.rwinx_exists k K) as (a & ev & A2 & W).
 pose proof (lin3exg_class.date_of_window k a ev K ltac:(lia) W) as Dt. rewrite Dt,Z2Nat.id in E by (destruct ev;lia).
 pose proof (lin3exf_root.even_half a ev ltac:(lia)) as (E1 & E2). cbv zeta in E1,E2. rewrite E in E1,E2.
 pose proof (lin3exg_class.a_range k a ev K ltac:(lia) W) as (R1 & R2).
 apply cell_tx;[exact K|destruct ev;lia| |];rewrite E1,E2.
 - apply (date_strict k a ev K A2). exact W.
 - apply (class_strict k a ev r K A2 R2). exact (proj1 (lin3exg_class.class_at k a ev K ltac:(lia) W r) P).
Qed.
Theorem root_halfx S0 S1 k : (7<=k)%nat -> ((exists r C,@rootTx (lin3ex7_exact.ex S0 S1) k r C=true) <-> ~lin3exg_class.rootNoLaw k).
Proof.
 intro K. rewrite <-(lin3exg_class.root_law_half k K). split.
 - intros (r & C & H). exists r. exact (proj2 (rootTx_sound _ k r C K H)).
 - intros (r & H). exists r,(Z.of_nat (rootDate k)). apply (rootTx_iff S0 S1 k r _ K). split;[reflexivity|exact H].
Qed.

(* ---- the old gaps contain the two no-law intervals; regular levels; both halves *)
Theorem nolaw_old k : (7<=k)%nat -> lin3exg_class.rootNoLaw k -> lin3exf_root.rootGapAt k.
Proof.
 intros K (a & ev & A2 & W & G). exists a,ev. split;[exact A2|]. clear W. pose proof (lin3exf_root.xr_pos k a K ltac:(lia)) as Xp.
 assert (Ap:0<2^pK k) by (apply Z.pow_pos_nonneg;[lia|pose proof (lin3exf_size.p_big k K);lia]). revert Xp Ap G. generalize (XR k a) (2^pK k). clear. intros X A Xp Ap G.
 unfold lin3exg_class.rgapx in G. unfold lin3exf_root.rwin,lin3exf_root.rgap. rewrite lin3exf_root.n1_val,lin3exf_root.n2_val,lin3exf_root.cl_val.
 change lam2 with 68317413376 in *. change (lin3e27_geo.muL 68317413376) with 273269653501 in *.
 let e:=eval vm_compute in Ex in change Ex with e in G. change (2^32) with 4294967296 in *. change (2^37) with 137438953472. change (2^30) with 1073741824. change (2^35) with 34359738368.
 destruct ev;destruct G as (G1 & G2);(split;[split;lia|]);[left;split;lia|right;left;split;lia].
Qed.
Lemma stopgap_old k : (7<=k)%nat -> lin3exf_stopx.gapAtx k -> lin3exd_stop.gapAt k.
Proof.
 intros K (Q & Q1 & W & G). exists Q. split;[exact Q1|split;[exact W|]].
 assert (Ap:0<2^pK k) by (apply Z.pow_pos_nonneg;[lia|pose proof (lin3exf_size.p_big k K);lia]). pose proof (lin3w02_s16gen.measured_pos k (Z.to_nat Q)) as Bp.
 revert Ap Bp G. generalize (2^pK k) (lin3e699_pin.measured k (Z.to_nat Q)). clear. intros A B Ap Bp G. unfold lin3exf_stopx.gapx in G. unfold lin3exd_stop.gap. lia.
Qed.
Lemma levelX_seven k : (k mod 4=2 \/ k mod 4=3)%nat -> lin3ex7_all.levelX k -> (7<=k)%nat.
Proof.
 intros M H. apply lin3ex7_all.levelX_enough in H. destruct H as (w & t & T). unfold lin3ex7_levels.tableW in T.
 destruct M as [M|M];rewrite M in T;destruct t;try discriminate T;apply lin3ex7_c_y03_num.both in T;destruct T as (T & _);apply Nat.leb_le in T;lia.
Qed.
Theorem levelX_nolaw k : (k mod 4=2 \/ k mod 4=3)%nat -> lin3ex7_all.levelX k -> ~lin3exf_stopx.gapAtx k /\ ~lin3exg_class.rootNoLaw k.
Proof.
 intros M H. pose proof (levelX_seven k M H) as K. destruct (lin3exf_reg.levelX_both k M H) as (A & B).
 split;[intro G;exact (A (stopgap_old k K G))|intro G;exact (B (nolaw_old k K G))].
Qed.
Theorem halves S0 S1 k : (7<=k)%nat ->
 ((exists s Q r C,@lin3exf_stopx.stopTx (lin3ex7_exact.ex S0 S1) k s Q=true /\ @rootTx (lin3ex7_exact.ex S0 S1) k r C=true) <-> ~lin3exf_stopx.gapAtx k /\ ~lin3exg_class.rootNoLaw k).
Proof.
 intro K. rewrite <-(lin3exf_stopx.stop_halfx S0 S1 k K),<-(root_halfx S0 S1 k K). split.
 - intros (s & Q & r & C & H1 & H2). split;[exists s,Q;exact H1|exists r,C;exact H2].
 - intros ((s & Q & H1) & (r & C & H2)). exists s,Q,r,C. split;assumption.
Qed.
