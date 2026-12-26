From L3 Require lin3xe0_num lin3s7_blk lin3e35_hcr lin3e108_l1b lin3e0_fastphi lin3e108_end lin3e35_cst lin3d16_comp lin3d14_kappa lin3z07_low lin3m2_rcfg lin3s6_kd lin3xw6_chain lin3xw6b_core lin3e35_kap.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b1_jump lin3e35_kap lin3e37_lean lin3e83_law lin3e93_sweep lin3e108_end lin3d16_comp lin3d27_death.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
From L3 Require Import lin3xw6_chain lin3xw6b_core.
(* lin3xw6b_land: THE DEFICIT CHAIN LANDS BELOW 75/16, the level a variable.
   With a = 2^pK k, Y = c 2^v, u = uK k and the head deficit df given by 45 df = 24 X + 150 - D (X = 16 a^4, D = DT a Y u of lin3xw6b_core),
   under 60/13 < a/Y < 75/16, 4 <= v, 1 <= c and pK k + 4k + 27 <= 3v, the deterministic search lin3xw6_chain.chainF returns Some.
   dseq: the deficits of the chain; closed: 45 d_m = 24 4^(PK-m) + 150 - 4^m D (by induction on the pay);
   window_low: Kd n + Tthr n = 2 L_n + 4; descent: below a level whose window misses d, the empty sliver (lin3xw6b_core.sliver) puts d in a lower window;
   land: by induction on the fuel, every step has 4m + v + 3 <= pK, |d_m| >= a^3, and the last deficit is <= -a^3 <= -X0. *)
Lemma window_low n : (1<=n)%nat -> Kd n+Tthr n=2*Z.of_N (LpN n)+4.
Proof.
 intro N. rewrite <-lin3m2_rcfg.KdF_eq,<-lin3s6_kd.KdC_eq,(lin3e35_cst.KdC_gen n N).
 unfold Tthr,lin3d14_kappa.e. pose proof (lin3z07_low.SW_kapG n N) as S. lia.
Qed.
Lemma four_L n : 3*Z.of_N (LpN n)+1=4^(Z.of_nat n+1).
Proof. rewrite <-lin3e35_hcr.pow4_L. f_equal. lia. Qed.
Lemma ukg_up n : (1<=n)%nat -> UKg n<=8*Z.of_N (LpN n).
Proof. intro N. rewrite (lin3e108_end.UKg_gen n N). lia. Qed.
Lemma ukg_nonneg n : (1<=n)%nat -> 0<=UKg n.
Proof. intro N. pose proof (lin3e108_l1b.UKg_lo n N). pose proof (lin3e35_kap.LpN_lin n). lia. Qed.
Lemma findE_none k d L : forall n e,findE k d L e n=None -> forall x,(x<n)%nat -> ~(Kd (L-(e+x))+Tthr (L-(e+x))<=d<=UKg (L-(e+x))).
Proof.
 induction n as [|n IH];intros e F x X W;[lia|]. cbn [findE] in F.
 destruct (Kd (L-e)+Tthr (L-e) <=? d) eqn:A;destruct (d<=?UKg (L-e)) eqn:B;cbn [andb] in F;try discriminate.
 - destruct x as [|x];[apply Z.leb_nle in B;replace (e+0)%nat with e in W by lia;lia|].
   apply (IH (S e) F x ltac:(lia)). replace (S e+x)%nat with (e+S x)%nat by lia. exact W.
 - destruct x as [|x];[apply Z.leb_nle in A;replace (e+0)%nat with e in W by lia;lia|].
   apply (IH (S e) F x ltac:(lia)). replace (S e+x)%nat with (e+S x)%nat by lia. exact W.
 - destruct x as [|x];[apply Z.leb_nle in A;replace (e+0)%nat with e in W by lia;lia|].
   apply (IH (S e) F x ltac:(lia)). replace (S e+x)%nat with (e+S x)%nat by lia. exact W.
Qed.
Section Land.
Variable k : nat.
Hypothesis K7 : (7<=k)%nat.
Variables v c df : Z.
Notation P := (pK k).
Notation a := (2^pK k).
Notation u := (uK k).
Let Y := c*2^v.
Hypothesis V4 : 4<=v.
Hypothesis C1 : 1<=c.
Hypothesis Lo : 300*Y<65*a.
Hypothesis Hi : 16*a<75*Y.
Hypothesis V3 : P+4*Z.of_nat k+27<=3*v.
Let D := DT a Y u.
Hypothesis HD : 45*df=24*(16*(a*a*a*a))+150-D.
Lemma P_big : 579<=P.
Proof. pose proof (lin3e92_crossz.pK_big k ltac:(lia)). lia. Qed.
Lemma v_le : v<=P.
Proof.
 pose proof P_big as Pb. destruct (Z.le_gt_cases v P) as [H|H];[exact H|exfalso].
 assert (2^P<2^v) by (apply Z.pow_lt_mono_r;lia). unfold Y in Lo.
 pose proof (mle 1 c (2^v) ltac:(apply Z.pow_nonneg;lia) C1). lia.
Qed.
Lemma u_le : 0<=u<=a.
Proof.
 unfold uK. split;[apply Z.pow_nonneg;lia|].
 change 4 with (2^2). rewrite <-Z.pow_mul_r by lia. apply Z.pow_le_mono_r;[lia|].
 pose proof (lin3e92_crossz.pK_big k ltac:(lia)). lia.
Qed.
Lemma PKz : Z.of_nat (PK k)=2*P+2.
Proof. unfold PK,pK. lia. Qed.
Fixpoint dseq (m:nat) : Z := match m with O => df | S m' => 4*dseq m'-12-6*Z.of_N (LpN (PK k-m'-1)) end.
Theorem closed m : (m<PK k)%nat -> 45*dseq m=24*4^(Z.of_nat (PK k-m))+150-4^(Z.of_nat m)*D.
Proof.
 induction m as [|m IH];intro M.
 - cbn [dseq]. rewrite HD. replace (PK k-0)%nat with (PK k) by lia. rewrite <-p4_eq,(lin3xe0_num.p4PK k K7). change (4^Z.of_nat 0) with 1. ring.
 - cbn [dseq]. pose proof (IH ltac:(lia)) as H. pose proof (four_L (PK k-m-1)) as F.
   replace (Z.of_nat (PK k-m-1)+1) with (Z.of_nat (PK k-m)) in F by lia.
   replace (Z.of_nat (PK k-m)) with (Z.of_nat (PK k-S m)+1) in F,H by lia.
   rewrite Z.pow_add_r in F,H by lia. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia.
Qed.
Lemma QS m : (m<=PK k)%nat -> 4^(Z.of_nat m)*4^(Z.of_nat (PK k-m))=16*(a*a*a*a).
Proof.
 intro M. rewrite <-Z.pow_add_r by lia. replace (Z.of_nat m+Z.of_nat (PK k-m)) with (Z.of_nat (PK k)) by lia.
 rewrite <-p4_eq. exact (lin3xe0_num.p4PK k K7).
Qed.
Lemma Q2 m : 4^(Z.of_nat m)=2^(2*Z.of_nat m).
Proof. change 4 with (2^2). rewrite <-Z.pow_mul_r by lia. reflexivity. Qed.
Lemma step_facts m : (4*Z.of_nat m+v<=P+1) ->
 (0<dseq m -> 4*Z.of_nat m+v+3<=P) /\ (0<dseq m -> a*a*a<=dseq m) /\ (dseq m<=0 -> a*a*a<=-dseq m).
Proof.
 intro M. pose proof P_big. pose proof v_le. pose proof u_le.
 assert (Mk:(m<PK k)%nat) by (pose proof PKz;lia).
 apply (core P v c u ltac:(lia) V4 v_le C1 Lo Hi u_le (Z.of_nat m) (dseq m) (4^(Z.of_nat m)) (4^(Z.of_nat (PK k-m))) ltac:(lia) M (Q2 m) (QS m ltac:(lia))).
 exact (closed m Mk).
Qed.
Lemma pow2_lin x : 0<=x -> x<2^x.
Proof. intro H. apply Z.pow_gt_lin_r;lia. Qed.
Lemma sliver_at m n : 4*Z.of_nat m+v+3<=P -> (P0K k<n)%nat -> (n<=2*P0K k+1)%nat ->
 ~(8*4^(Z.of_nat n+1)-15*Z.of_nat n-14<3*dseq m<8*4^(Z.of_nat n+1)+10).
Proof.
 intros M N1 N2. pose proof P_big. pose proof v_le. pose proof u_le.
 assert (Mk:(m<PK k)%nat) by (pose proof PKz;lia).
 assert (Pz:P=Z.of_nat (P0K k)) by reflexivity.
 apply (sliver P v c u ltac:(lia) V4 v_le C1 Lo Hi u_le (Z.of_nat m) (dseq m) (4^(Z.of_nat m)) (4^(Z.of_nat (PK k-m))) (Z.of_nat n) (4^(Z.of_nat n+1)) ltac:(lia) M (Q2 m) (closed m Mk)).
 - exists (2^(2*Z.of_nat (PK k-m)-v)). change 4 with (2^2). rewrite <-Z.pow_mul_r by lia. rewrite <-Z.pow_add_r by (pose proof PKz;lia). f_equal. ring.
 - exists (2^(2*(Z.of_nat n+1)-v)). change 4 with (2^2). rewrite <-Z.pow_mul_r by lia. rewrite <-Z.pow_add_r by lia. f_equal. ring.
 - lia.
 - (* Q (3840 u + 876) + 450 P + 810 < 2^v *)
   assert (E1:4^(Z.of_nat m)*(3840*u+876)<=2^(2*Z.of_nat m+2*Z.of_nat k+13)).
   { rewrite Q2. unfold uK. change 4 with (2^2). rewrite <-Z.pow_mul_r by lia.
     rewrite !Z.pow_add_r by lia. change (2^13) with 8192.
     assert (1<=2^(2*Z.of_nat k)) by (change 1 with (2^0);apply Z.pow_le_mono_r;lia).
     assert (0<2^(2*Z.of_nat m)) by (apply Z.pow_pos_nonneg;lia).
     pose proof (mle (3840*2^(2*Z.of_nat k)+876) (8192*2^(2*Z.of_nat k)) (2^(2*Z.of_nat m)) ltac:(lia) ltac:(lia)). lia. }
   assert (E2:2^(2*Z.of_nat m+2*Z.of_nat k+13)<=2^(v-2)) by (apply Z.pow_le_mono_r;lia).
   assert (E3:450*P+810<=2^(v-2)).
   { pose proof (pow2_lin (v-13) ltac:(lia)) as L1. replace (v-2) with (11+(v-13)) by ring. rewrite Z.pow_add_r by lia. change (2^11) with 2048. lia. }
   assert (E4:2^v=2*2^(v-2)+2*2^(v-2)) by (replace v with (2+(v-2)) at 1 by ring;rewrite Z.pow_add_r by lia;change (2^2) with 4;ring).
   assert (0<2^(v-2)) by (apply Z.pow_pos_nonneg;lia). lia.
Qed.
(* below a window that misses d, the next window down holds d, or d is lower still *)
Lemma descent d L : (P0K k<L)%nat -> (L<=2*P0K k+1)%nat -> d<=UKg L -> 2*Z.of_N (LpN (S (P0K k)))+4<=d ->
 (forall n,(P0K k<n)%nat -> (n<=L)%nat -> ~(8*4^(Z.of_nat n+1)-15*Z.of_nat n-14<3*d<8*4^(Z.of_nat n+1)+10)) ->
 exists e,(e<L-P0K k)%nat /\ Kd (L-e)+Tthr (L-e)<=d<=UKg (L-e).
Proof.
 intros L1 L2 U Dlo SL.
 assert (C:forall e,(e<L-P0K k)%nat -> (exists x,(x<=e)%nat /\ Kd (L-x)+Tthr (L-x)<=d<=UKg (L-x)) \/ d<2*Z.of_N (LpN (L-e))+4).
 { induction e as [|e IH];intro E.
   - destruct (Z.le_gt_cases (2*Z.of_N (LpN L)+4) d) as [H|H].
     + left. exists 0%nat. split;[lia|]. replace (L-0)%nat with L by lia. rewrite (window_low L ltac:(lia)). lia.
     + right. replace (L-0)%nat with L by lia. exact H.
   - destruct (IH ltac:(lia)) as [H|H];[left;destruct H as (x & X & W);exists x;split;[lia|exact W]|].
     set (n:=(L-S e)%nat) in *.
     assert (En:(L-e)%nat=S n) by (unfold n;lia).
     rewrite En,lin3s7_blk.LpN_S in H.
     pose proof (SL n ltac:(unfold n;lia) ltac:(unfold n;lia)) as S0.
     pose proof (four_L n) as F.
     pose proof (lin3e108_l1b.UKg_lo n ltac:(unfold n;lia)) as Ul.
     assert (Hd:d<=8*Z.of_N (LpN n)-5*Z.of_nat n-2) by lia.
     destruct (Z.le_gt_cases (2*Z.of_N (LpN n)+4) d) as [H2|H2].
     + left. exists (S e). split;[lia|]. fold n. rewrite (window_low n ltac:(unfold n;lia)). lia.
     + right. fold n. exact H2. }
 destruct (C (L-P0K k-1)%nat ltac:(lia)) as [(x & X & W)|H].
 - exists x. split;[lia|exact W].
 - exfalso. replace (L-(L-P0K k-1))%nat with (S (P0K k)) in H by lia. lia.
Qed.
Theorem land f : forall m L,4*Z.of_nat m+v+3<=P -> P<4*(Z.of_nat m+Z.of_nat f) -> (P0K k<L)%nat -> (L<=2*P0K k+1)%nat ->
 0<dseq m<=UKg L -> chainF k f (PK k-m) L (dseq m)<>None.
Proof.
 induction f as [|f IH];intros m L M Fm L1 L2 (D0 & DU).
 { exfalso. pose proof v_le. lia. }
 pose proof P_big as Pb. pose proof v_le as Vp.
 assert (Pz:P=Z.of_nat (P0K k)) by reflexivity.
 assert (PK2:(PK k=2*P0K k+2)%nat) by reflexivity.
 destruct (step_facts m ltac:(lia)) as (_ & Mag & _). pose proof (Mag D0) as Dm.
 set (d:=dseq m) in *.
 assert (A2:a*a=p4 (P0K k)) by (symmetry;exact (lin3xe0_num.p4P0 k K7)).
 assert (Ab:1048576<=a) by exact (proj1 (lin3xe0_num.a_big k K7)).
 assert (A3:1048576*(a*a)<=a*a*a) by (pose proof (mle 1048576 a (a*a) ltac:(apply Z.mul_nonneg_nonneg;lia) Ab);lia).
 pose proof (four_L (S (P0K k))) as F1.
 assert (F1':4^(Z.of_nat (S (P0K k))+1)=16*(a*a)).
 { replace (Z.of_nat (S (P0K k))+1) with (2+Z.of_nat (P0K k)) by lia. rewrite Z.pow_add_r by lia. rewrite <-p4_eq,<-A2. reflexivity. }
 assert (Dlo:2*Z.of_N (LpN (S (P0K k)))+4<=d) by lia.
 destruct (descent d L L1 L2 DU Dlo (fun n N1 N2 => sliver_at m n M N1 ltac:(lia))) as (e & Er & W).
 cbn [chainF].
 destruct (findE k d L 0 (L-P0K k)) as [r|] eqn:Fe.
 2:{ exfalso. apply (findE_none k d L _ 0 Fe e Er). replace (0+e)%nat with e by lia. exact W. }
 destruct (findE_ok k d L _ _ _ Fe) as (_ & Rr & (W1 & W2)).
 set (L':=(L-r)%nat) in *.
 set (d':=4*d-12-6*Z.of_N (LpN (PK k-m-1))).
 assert (Ed':d'=dseq (S m)) by reflexivity.
 destruct (step_facts (S m) ltac:(lia)) as (Pos' & Mag' & Neg').
 rewrite <-Ed' in Pos',Mag',Neg'.
 assert (Ul:0<=UKg L') by (apply ukg_nonneg;unfold L';lia).
 assert (Wb:d'<=UKg L').
 { destruct (Z.le_gt_cases d' 0) as [H|H];[lia|].
   (* d' > 0: L' >= PK-m-2, and d' < 24/45 4^(PK-m-1) + 4 *)
   pose proof (closed (S m) ltac:(lia)) as Cl. rewrite <-Ed' in Cl.
   assert (Dp:0<D) by (apply (D_pos P v c u);try lia;exact u_le).
   assert (0<4^(Z.of_nat (S m))) by (apply Z.pow_pos_nonneg;lia).
   assert (Qd:0<4^(Z.of_nat (S m))*D) by (apply Z.mul_pos_pos;lia).
   pose proof (ukg_up L' ltac:(unfold L';lia)) as Uu.
   pose proof (four_L L') as FL.
   pose proof (four_L (PK k-m-1)) as Fp. replace (Z.of_nat (PK k-m-1)+1) with (Z.of_nat (PK k-m)) in Fp by lia.
   assert (Lb:(PK k-m-2<=L')%nat).
   { destruct (Nat.le_gt_cases (PK k-m-2) L') as [X|X];[exact X|exfalso].
     assert (4^(Z.of_nat L'+1)*16<=4^(Z.of_nat (PK k-m))).
     { replace (Z.of_nat (PK k-m)) with ((Z.of_nat L'+1)+(Z.of_nat (PK k-m)-Z.of_nat L'-1)) by ring.
       rewrite (Z.pow_add_r 4 (Z.of_nat L'+1)) by lia. apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;lia|].
       change 16 with (4^2). apply Z.pow_le_mono_r;lia. }
     unfold d' in H. lia. }
   pose proof (lin3e108_l1b.UKg_lo L' ltac:(unfold L';lia)) as Ul2.
   assert (Lm:3*Z.of_N (LpN (PK k-m-2))+1<=3*Z.of_N (LpN L')+1) by (apply lin3xv3_lwin.LpN_le;exact Lb).
   pose proof (four_L (PK k-m-2)) as F2. replace (Z.of_nat (PK k-m-2)+1) with (Z.of_nat (PK k-S m)) in F2 by lia.
   assert (Big:1048576<=4^(Z.of_nat (PK k-S m))).
   { change 1048576 with (4^10). apply Z.pow_le_mono_r;lia. }
   assert (Lsmall:5*Z.of_nat L'+2<=4^(Z.of_nat (PK k-S m))).
   { set (x:=Z.of_nat (PK k-S m)) in *. pose proof (pow2_lin x ltac:(lia)).
     assert (E4:4^x=2^x*2^x) by (change 4 with (2^2);rewrite <-Z.pow_mul_r,<-Z.pow_add_r by lia;f_equal;ring).
     assert (1024<=2^x) by (change 1024 with (2^10);apply Z.pow_le_mono_r;lia).
     pose proof (mle 1024 (2^x) (2^x) ltac:(lia) ltac:(lia)). lia. }
   lia. }
 assert (Dle:p4 (P0K k)+12<=3*d) by lia.
 assert (B1:Nat.leb (P0K k+2) (PK k-m)=true) by (apply Nat.leb_le;lia).
 assert (B2:(d'<=?UKg L')=true) by (apply Z.leb_le;exact Wb).
 assert (B3:(p4 (P0K k)+12<=?3*d)=true) by (apply Z.leb_le;exact Dle).
 fold L'. fold d'. rewrite B1,B2,B3. cbn [andb].
 destruct (d'<=?0) eqn:Z0.
 - apply Z.leb_le in Z0. pose proof (Neg' Z0) as Ng.
   assert (B4:(p4 (P0K k)<=?-d')=true) by (apply Z.leb_le;lia). rewrite B4. discriminate.
 - apply Z.leb_nle in Z0.
   replace (PK k-m-1)%nat with (PK k-S m)%nat by lia.
   pose proof (Pos' ltac:(lia)) as M'.
   assert (IHc:chainF k f (PK k-S m) L' (dseq (S m))<>None).
   { apply IH;[lia|lia|unfold L';lia|unfold L';lia|split;[lia|rewrite <-Ed';exact Wb]]. }
   rewrite <-Ed' in IHc. destruct (chainF k f (PK k-S m) L' d');[discriminate|congruence].
Qed.
Theorem land_top : chainF k (PK k) (PK k) (PK k-1) df<>None.
Proof.
 pose proof P_big as Pb. pose proof v_le as Vp. pose proof u_le as Uu.
 destruct (step_facts 0 ltac:(lia)) as (Pos & Mag & Neg).
 assert (D0:0<dseq 0).
 { destruct (Z.le_gt_cases (dseq 0) 0) as [H|H];[|exact H]. exfalso.
   (* the head deficit is positive: 45 df = 384 a^4 + 150 - D and 300 Y < 65 a *)
   pose proof (Neg H) as N0. cbn [dseq] in N0.
   pose proof (low_bounds P v c u ltac:(lia) V4 Vp C1 Lo Hi Uu) as (L0 & L1).
   fold Y in L0,L1. unfold D,DT in HD. set (lw:=lowT a Y u) in *.
   assert (Ab:1048576<=a) by exact (proj1 (lin3xe0_num.a_big k K7)).
   assert (E0:16<=65*a-300*Y).
   { pose proof (pow_split 2 v P ltac:(lia) Vp) as Ea.
     assert (Ee:65*a-300*Y=2^v*(65*2^(P-v)-300*c)) by (unfold Y;rewrite Ea at 1;ring).
     assert (16<=2^v) by (change 16 with (2^4);apply Z.pow_le_mono_r;lia).
     destruct (mul_ge_one (2^v) (65*2^(P-v)-300*c) ltac:(lia) ltac:(intro E;rewrite E in Ee;lia));lia. }
   assert (E1:16*(a*a*a)<=(65*a-300*Y)*(a*a*a)) by (apply mle;[apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg|];lia|lia]).
   assert (E2:45*dseq 0=384*(a*a*a)*(65*a-300*Y)+150-lw) by (cbn [dseq];rewrite HD;ring).
   lia. }
 pose proof (Pos D0) as M.
 replace (PK k) with (PK k-0)%nat at 2 by lia.
 apply land;[lia|unfold PK,pK;lia|unfold PK;lia|unfold PK;lia|].
 split;[exact D0|].
 (* df <= UKg (PK-1) *)
 pose proof (closed 0 ltac:(unfold PK;lia)) as Cl. replace (PK k-0)%nat with (PK k) in Cl by lia.
 assert (Dp:0<D) by (apply (D_pos P v c u);try lia;exact Uu).
 change (4^Z.of_nat 0) with 1 in Cl.
 pose proof (lin3e108_l1b.UKg_lo (PK k-1) ltac:(unfold PK;lia)) as Ul.
 pose proof (four_L (PK k-1)) as F. replace (Z.of_nat (PK k-1)+1) with (Z.of_nat (PK k)) in F by (unfold PK;lia).
 assert (Big:1048576<=4^(Z.of_nat (PK k))) by (change 1048576 with (4^10);apply Z.pow_le_mono_r;pose proof PKz;lia).
 assert (Ls:5*Z.of_nat (PK k-1)+2<=4^(Z.of_nat (PK k))).
 { set (x:=Z.of_nat (PK k)) in *. pose proof (pow2_lin x ltac:(lia)).
   assert (E4:4^x=2^x*2^x) by (change 4 with (2^2);rewrite <-Z.pow_mul_r,<-Z.pow_add_r by lia;f_equal;ring).
   assert (1024<=2^x) by (change 1024 with (2^10);apply Z.pow_le_mono_r;unfold x;pose proof PKz;lia).
   pose proof (mle 1024 (2^x) (2^x) ltac:(lia) ltac:(lia)). unfold x in *. lia. }
 lia.
Qed.
End Land.
