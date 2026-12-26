From L3 Require lin3f79_base.
From Coq Require Import List Lia ZArith.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3v13_slot lin3e735_full lin3v07_zero lin3m2_ahalf lin3e17_ret lin3f27_link.
From L3 Require Import lin3e77_real lin3e105_skel lin3f10_guard lin3f23_read lin3e723_intro lin3e707_cost lin3f23_bottom lin3e714_step lin3e131_foldw lin3e136_foldv lin3e714_train lin3e714_reserve lin3i03_meter lin3b2_rle lin3e20_zone lin3e111_marg lin3e107_cfold lin3f79_pot lin3xb8_zeron.
From L3 Require Import lin3b1_jump lin3e17_val lin3e51_blife lin3e51_wakef lin3e107_cons.
From L3 Require Import lin3e131_tgw lin3e735_band.
From L3 Require Import lin3e707_train lin3e723_word lin3e39_sz lin3e123_tg lin3e731_render lin3e93_sweep.
From L3 Require lin3xu3_num.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 BQ.
(* lin3xu3_core: THE READING BEHIND THE SHORTER CHILD, route free.
   Tape: two markers C0 and G, the frozen child word of size 2P+2 (WOv (2P+3)), the rest g1 of the fee; then either nothing more of this row (case I) or the older frozen word of size 2P+3 (case II).
   x = the head digit the register carries on KE / KV: x = 1 on the pinch, the fold and the line (step relation StepM), x = 0 on the child (StepOKL).  No stop, no root, no row, no level. *)
Definition StepX (x:nat) := match x with 0 => lin3f79_base.StepOKL | _ => StepM end.
Lemma StepX_trans x s o1 a1 s1 o2 a2 s2 : StepX x s o1 a1 s1 -> StepX x s1 o2 a2 s2 -> StepX x s (fun r=>o1 (o2 r)) (a1+a2) s2.
Proof. destruct x;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _)|exact (StepM_trans _ _ _ _ _ _ _)]. Qed.
Lemma itemX x s it d : vitemV s it=Some d -> StepX x s (itemV it) (ilenV1 it) d.
Proof. intro H. destruct x;[exact (lin3f79_base.vitemVC_okL _ _ _ H)|exact (vitemVM_ok _ _ _ H)]. Qed.
(* the child register's length law through a zero word *)
Section Law.
Local Open Scope Z_scope.
Local Opaque lval.
Lemma cellsE p g2 : (1<=p)%nat -> (bnE p<=g2)%N ->
 Z.of_nat (length (fzBL p (N.to_nat g2)))<=14+Z.of_N (g2-bnE p)+16*Z.of_N (6*LpN p)+1000.
Proof.
 intros Hp Hg. pose proof (lin3e98_frz0.frz_room0 p) as HN.
 unfold fzBL. rewrite !length_app,flat_len,!len_p1. cbn [rl rtl] in *. pose proof (Lp_ge p). unfold bnE in *. rewrite LpN_eq. lia.
Qed.
Lemma vfrz0n_law s p g2 s1 W G : vfrz0n s p g2=Some s1 -> Rep s W G ->
 16*ivS s1+Z.of_nat (length (fzBL p (N.to_nat g2)))
 <=16*ivS s+Z.of_nat (length (fbL p (N.to_nat (g2-bnE p))))+Phi s1-Phi s.
Proof.
 destruct s as [[[k Hd] q] Iv]. intros H HR. destruct (rep_up _ _ _ _ _ _ HR) as [HH UP].
 pose proof (low_iv Hd q Iv HH) as LO. rewrite fbL_len. unfold vfrz0n in H. cbv zeta in H.
 brk H;props;match goal with E:(bnE p<=?g2)%N=true |- _ => apply N.leb_le in E;pose proof (cellsE p g2 ltac:(assumption) E) end;
 getS H s1;fin2 HH q.
Qed.
End Law.
Theorem zeroN_motion s p g a : vzeroN s p g=Some a ->
 lin3f79_base.StepOKL s (fun r=>fzB p ([S0]^^(N.to_nat g) *> r)) (length (fzBL p (N.to_nat g))) a.
Proof.
 intro H0. pose proof H0 as H. unfold vzeroN in H.
 destruct (vfrz0n s p g) as [u|] eqn:E1;[|discriminate].
 destruct (vtrain u (dtsN p)) as [v|] eqn:E2;[|discriminate].
 pose proof (lin3f79_base.StepOKL_trans u _ _ v _ _ a (lin3f79_base.vtrainC_okL (dtsN p) u v E2) (lin3f79_base.vendC_okL v false (g-bnE p) a H)) as B.
 apply lin3f79_base.StepOKL_intro;[exact (zeroN_run s p g a H0)|].
 intros W G HR. destruct (vfrz0n_ok s p g u E1 W G HR (const S0) 0 (const S0)) as (W1 & G1 & n1 & HR1 & _).
 pose proof (vfrz0n_law s p g u W G E1 HR) as F1. pose proof (lin3f79_base.StepOKL_law _ _ _ _ _ _ B HR1) as L2.
 rewrite fbL_len in F1. unfold Law in *. change (length (endc false)) with 14 in L2. lia.
Qed.
(* the older frozen word (size 2P+3) entered from K1 with residue 1, for either head digit h: lin3e735_full.lone_B is the case h = 0 *)
Lemma wake_h r X h q p s g :
 (1<=r)%Z -> (64<=X)%Z -> 64<=q -> (BQ q<=X)%Z -> (BQ q<=Z.of_N (6*LpN p)<=X)%Z ->
 bchk p g=true -> margin r X K1 h q 1 s ->
 exists a,vfrzW s p g=Some a /\ pW s p=p /\ bnW s p=bneed p /\ margin r X K1 (flipH h) (if Nat.eqb h 1 then S q else q) 0 a.
Proof.
 intros R A Q C [L U] G F.
 destruct (bounds r _ _ _ _ _ _ R A C F) as (m & M & B & D).
 destruct F as (F & _). destruct s as [[[j Hd] v] I].
 destruct F as (-> & E & -> & H).
 assert (Y:bres I=1) by (unfold bokP in H;lia).
 destruct (frz1F_mg Hd q I p m ltac:(lia) M B L Y) as (a & J & T & V).
 exists a. unfold vfrzW,pW,bnW,isW. rewrite Y,G. cbn [Nat.eqb].
 split;[exact J|]. split;[reflexivity|]. split;[reflexivity|]. split.
 - pose proof (frz1F_sk _ _ _ _ _ J Y) as Fits. rewrite E in Fits. exact Fits.
 - eexists. split;[exact T|]. unfold keep in *. cbn [isV] in *. nia.
Qed.
Lemma train_h r P h p q s :
 (1<=r)%Z -> 128<=P -> 1<=p<=P -> 64<=q -> q+p<=limit P -> margin r (p4 P) K1 h q 0 s ->
 exists d,vtrain s (dtsN p)=Some d /\ margin r (p4 P) K1 h (q+p) 2 d.
Proof.
 intros R L J Q U F. destruct p as [|p];[lia|].
 destruct (bank_marker r (p4 P) K1 h q 0 s (6*lin3e0_fastphi.LpF p)%N R
   (small_cost P q L ltac:(unfold limit in U;lia)) (big_price _ L) Q
   ltac:(discriminate) F (N2Z.is_nonneg _) (proj2 (six_bound _ _ ltac:(exact (Nat.le_trans _ _ _ (Nat.le_succ_diag_r _) (proj2 J))))))
   as (u & E & H).
 rewrite lin3e111_int.six_res in H. replace (q+S p) with (S q+p) by lia.
 cbn [vtrain dtsN]. rewrite E.
 exact (scale_six r P K1 h p R L ltac:(discriminate) ltac:(lia) (S q) u ltac:(lia) ltac:(lia) H).
Qed.
Lemma close_h r X h q s g :
 (1<=r)%Z -> (64<=X)%Z -> 64<=q -> (BQ q<=X)%Z -> (BQ q<=Z.of_N g<=64*X)%Z -> margin r X K1 h q 2 s ->
 exists a,vend s false g=Some a /\ margin r X KV h (q+3) (rN g) a.
Proof.
 intros R A Q C [L U] F.
 destruct (bounds r _ _ _ _ _ _ R A C F) as (m & M & B & D).
 destruct F as (F & _). destruct s as [[[j Hd] v] I].
 pose proof F as (-> & _ & -> & H).
 assert (K:kend (K1,h,q,2) false (rN g)=Some (KV,h,3+q,rN g)) by reflexivity.
 destruct (vend_mg K1 Hd q I false g m ltac:(lia) M B L (kend_law _ _ _ _ _ _ _ _ K H)) as (a & E & J & T).
 exists a. split;[exact E|]. split.
 - replace (q+3) with (3+q) by lia. eapply vend_sk;[exact E|exact F|exact K].
 - eexists. split;[exact J|]. unfold keep,endM,endR in *. cbn [isV] in *. nia.
Qed.
Theorem lone_word r P h q s g : let p:=2*P+3 in h<=1 ->
 (1<=r)%Z -> 128<=P -> P mod 4=0 -> ChSz P -> 64<=q -> q+1<=limit P ->
 priceB P g -> residueB P g=3 -> margin r (p4 (Pnx P)) K1 h q 1 s ->
 exists a,vitemV s (Bword P g)=Some a /\ margin r (p4 (Pnx P)) KV (1-h) (q+h+p+3) 3 a.
Proof.
 intros p H1 R L D Word Q U B T H.
 destruct (long_price P q L ltac:(lia)) as ([A C] & E).
 destruct (long_price P (q+h) L ltac:(lia)) as ([_ A0] & E1).
 destruct (spare_cost _ L) as [[Y F] G].
 destruct (full_cost _ _ L D B T) as (J & W & Z0). fold p in A,A0,C,E,E1,Y,F,G,J,W,Z0.
 assert (I:128<=Pnx P) by (unfold Pnx;lia).
 pose proof (big_price _ I) as X.
 destruct (wake_h r (p4 (Pnx P)) h q p s g R X Q ltac:(lia) ltac:(lia)
   (bchk_fz _ _ (child_length _ Word) ltac:(lia) J) H) as (a & Eq & Pw & Bw & Next).
 assert (Next1:margin r (p4 (Pnx P)) K1 (1-h) (q+h) 0 a).
 { destruct h as [|[|h]];[| |clear -H1;lia];cbn [flipH Nat.eqb Nat.sub] in *;[rewrite Nat.add_0_r|rewrite Nat.add_1_r];exact Next. }
 destruct (train_h r _ (1-h) p (q+h) a R I ltac:(unfold Pnx,p;lia) ltac:(lia) ltac:(lia) Next1) as (d & V & Last).
 destruct (close_h r _ (1-h) (q+h+p) d (g-bneed p)%N R X ltac:(lia) ltac:(lia) ltac:(lia) Last) as (y & O & End).
 rewrite Z0 in End. exists y. split;[|exact End].
 cbn [vitemV vitemW Bword asItem vobjW]. fold p. rewrite Eq,Pw,Bw,V. exact O.
Qed.
(* the frozen child word entered on KE with residue 0, for either register *)
Theorem child_word x r P p q s g : x<=1 ->
 rOK r -> 128<=P -> 1<=p<=P -> 66<=q -> q+p+1<=limit P ->
 (BQ q<=Z.of_N (6*LpN p))%Z -> (Z.of_N (6*LpN p)+40<=32*p4 P)%Z -> (bnE p<=g)%N ->
 (BQ (q+p)<=Z.of_N (g-bnE p))%Z -> (BQ (q+p+1)<=Z.of_N (g-bnE p)<=64*p4 P)%Z ->
 margin r (p4 P) KE x q 0 s ->
 exists len a,StepX x s (fun r=>fzB p ([S0]^^(N.to_nat g) *> r)) len a /\ margin r (p4 P) K1 (1-x) (q+p+2+x) (rN (g-bnE p)) a.
Proof.
 intros X01 R0 L J Q U Rm Sc G Bm Gp H. destruct x as [|[|x]];[| |exfalso;clear -X01;lia].
 - destruct (zeroN_word r P p q s g R0 L J ltac:(lia) ltac:(lia) Rm Sc G ltac:(lia) H) as (a & W & M).
   exists (length (fzBL p (N.to_nat g))),a. split;[exact (zeroN_motion _ _ _ _ W)|]. rewrite Nat.add_0_r. exact M.
 - destruct (zero_word r P p q s g R0 L J Q U Rm Sc G Gp H) as (a & W & M).
   exists (length (fzBL p (N.to_nat g))),a. split;[exact (zero_motion _ _ _ _ W)|]. replace (q+p+2+1) with (q+p+3) by lia. exact M.
Qed.
(* the register in front of the two markers: KE at size q, or (behind a tight row) KV at size q+1 *)
Definition frontX (x:nat) mg P q s : Prop := margin mg (p4 P) KE x q 3 s \/ margin mg (p4 P) KV x (S q) 3 s.
Theorem two_marks x mg P C0 G q s : 129<=P -> rOK mg -> rOK (mg+1) -> lin3xu3_num.marksOK P C0 G -> Pnx P+36<=q -> q+4*P+13<=limit P -> frontX x mg P q s ->
 exists len b,StepX x s (fun r=>lin3d25_train.trainR [N.to_nat C0;N.to_nat G] r) len b /\ margin (mg+1) (p4 (Pnx P)) KE x (S (S q)) 0 b.
Proof.
 intros L R0 R1 ((Cr & Cb) & (Gr & Gg)) Q Lim H. set (C:=Pnx P) in *.
 assert (I:129<=C) by (unfold C,Pnx;lia).
 pose proof (big_price C ltac:(lia)) as X1. assert (R:(1<=mg+1)%Z) by (unfold rOK in R1;lia).
 assert (Mono:(p4 P<=p4 C)%Z) by (apply lin3x11_debris.p4_mono;unfold C,Pnx;lia).
 assert (Cost:forall j,j<=2 -> (BQ (q+j)<=p4 P)%Z) by (intros j J;apply small_cost;[lia|unfold limit in Lim;lia]).
 pose proof (Cost 0 ltac:(lia)) as S0'. rewrite Nat.add_0_r in S0'. pose proof (Cost 1 ltac:(lia)) as S1'. rewrite Nat.add_1_r in S1'. clear Cost.
 assert (Mk:exists a,vmk s C0=Some a /\ margin (mg+1) (p4 C) KE x (S q) 3 a).
 { destruct H as [H|H].
   - pose proof (lift_any mg (p4 P) C KE x q 3 s R0 (p4_nonneg P) ltac:(lia) H) as H1.
     destruct (bank_marker (mg+1) (p4 C) KE x q 3 s C0 R ltac:(lia) X1 ltac:(lia) ltac:(discriminate) H1 ltac:(cbn [mkGc];lia) ltac:(lia)) as (a & E & V).
     rewrite Cr in V. exists a. exact (conj E V).
   - pose proof (lift_any mg (p4 P) C KV x (S q) 3 s R0 (p4_nonneg P) ltac:(lia) H) as H1.
     destruct (rejoin_any (mg+1) (p4 C) x (S q) s C0 R X1 ltac:(lia) ltac:(lia) H1 ltac:(lia) ltac:(lia)) as (a & E & V).
     rewrite Cr in V. exists a. exact (conj E V). }
 destruct Mk as (a & E1 & H1).
 destruct (bank_marker (mg+1) (p4 C) KE x (S q) 3 a G R ltac:(lia) X1 ltac:(lia) ltac:(discriminate) H1 ltac:(cbn [mkGc];lia) ltac:(lia)) as (b & E2 & H2).
 rewrite Gr in H2.
 assert (Mk1:vitemV s (VW (WM C0))=Some a) by exact E1. assert (Mk2:vitemV a (VW (WM G))=Some b) by exact E2.
 eexists. exists b. split;[exact (StepX_trans _ _ _ _ _ _ _ _ (itemX x _ _ _ Mk1) (itemX x _ _ _ Mk2))|exact H2].
Qed.
(* CASE I and the first half of CASE II: markers, child word, rest of the fee with residue r *)
Theorem read_child x mg P C0 G g1 r q s : x<=1 -> 129<=P -> rOK mg -> rOK (mg+1) -> lin3xu3_num.marksOK P C0 G -> lin3xu3_num.restOK P g1 r ->
 Pnx P+36<=q -> q+4*P+13<=limit P -> frontX x mg P q s ->
 exists obj len e,StepX x s obj len e /\ margin (mg+1) (p4 (Pnx P)) K1 (1-x) (q+2*P+6+x) r e /\
  forall T,den (trailRuns [C0;G] (sRuns (WOv (2*P+3))++(S0,g1)::T)) 0inf=obj (den T 0inf).
Proof.
 intros X01 L R0 R1 Mk (Gb & G1r & Gp) Q Lim H. set (C:=Pnx P) in *. set (p:=2*P+2) in *.
 destruct (two_marks x mg P C0 G q s L R0 R1 Mk Q Lim H) as (l1 & b & S1 & H2). fold C in H2.
 pose proof (limit_mono P C ltac:(unfold C,Pnx;lia)) as L1.
 assert (Mono:(p4 P<=p4 C)%Z) by (apply lin3x11_debris.p4_mono;unfold C,Pnx;lia).
 assert (Cost:forall j,j<=2*P+8 -> (BQ (q+j)<=p4 P)%Z) by (intros j J;apply small_cost;[lia|unfold limit in Lim;lia]).
 pose proof (Cost 2 ltac:(lia)) as S2. replace (q+2) with (S (S q)) in S2 by lia. pose proof (Cost (p+3) ltac:(unfold p;lia)) as S3. pose proof (Cost (p+2) ltac:(unfold p;lia)) as S3'. clear Cost.
 assert (Sq:(BQ (S (S q))<=Z.of_N (6*LpN p))%Z /\ (Z.of_N (6*LpN p)+40<=32*p4 C)%Z).
 { pose proof (lin3e35_hcr.pow4_L p) as E. rewrite <-p4_eq,p4S' in E. pose proof (lin3x11_debris.p4_mono p C ltac:(unfold C,p,Pnx;lia)) as M1. pose proof (lin3x11_debris.p4_mono P p ltac:(unfold p;lia)) as M2.
   pose proof (big_price P ltac:(lia)) as F. rewrite N2Z.inj_mul. change (Z.of_N 6) with 6%Z. lia. }
 destruct (child_word x (mg+1) C p (S (S q)) b g1 X01 R1 ltac:(unfold C,Pnx;lia) ltac:(unfold p,C,Pnx;lia) ltac:(unfold C,Pnx in Q;lia)
   ltac:(unfold p;lia) (proj1 Sq) (proj2 Sq) Gb ltac:(replace (S (S q)+p) with (q+(p+2)) by lia;lia) ltac:(replace (S (S q)+p+1) with (q+(p+3)) by lia;lia) H2) as (l2 & c & S4 & H3).
 rewrite G1r in H3.
 do 2 eexists. exists c. split;[exact (StepX_trans _ _ _ _ _ _ _ _ S1 S4)|].
 split;[replace (q+2*P+6+x) with (S (S q)+p+2+x) by (unfold p;lia);exact H3|].
 intro T. rewrite trailRuns_den,sRuns_den. replace (2*P+3) with (S p) by (unfold p;lia). rewrite WOv_fzB by (unfold p;lia). reflexivity.
Qed.
(* CASE II: the older frozen word stands behind, its gap gf *)
Theorem read_older x mg P C0 G g1 gf q s : x<=1 -> 129<=P -> P mod 4=0 -> ChSz P -> rOK mg -> rOK (mg+1) -> lin3xu3_num.marksOK P C0 G -> lin3xu3_num.restOK P g1 1 ->
 priceB P gf -> residueB P gf=3 -> Pnx P+36<=q -> q+4*P+13<=limit P -> frontX x mg P q s ->
 exists obj len e,StepX x s obj len e /\ margin (mg+1) (p4 (Pnx P)) KV x (q+4*P+13) 3 e /\
  forall T,den (trailRuns [C0;G] (sRuns (WOv (2*P+3))++(S0,g1)::runsB P (Some gf) T)) 0inf=obj (den T 0inf).
Proof.
 intros X01 L D4 Ch R0 R1 Mk Rs Pb Rb Q Lim H.
 destruct (read_child x mg P C0 G g1 1 q s X01 L R0 R1 Mk Rs Q Lim H) as (o1 & l1 & c & S1 & M1 & D1).
 destruct (lone_word (mg+1) P (1-x) (q+2*P+6+x) c gf ltac:(lia) ltac:(unfold rOK in R1;lia) ltac:(lia) D4 Ch ltac:(lia) ltac:(lia) Pb Rb M1) as (e & It & End).
 do 2 eexists. exists e. split;[exact (StepX_trans _ _ _ _ _ _ _ _ S1 (itemX x _ _ _ It))|].
 split.
 - replace (1-(1-x)) with x in End by lia. replace (q+4*P+13) with (q+2*P+6+x+(1-x)+(2*P+3)+3) by lia. exact End.
 - intro T. rewrite D1,frozen_rear. reflexivity.
Qed.
