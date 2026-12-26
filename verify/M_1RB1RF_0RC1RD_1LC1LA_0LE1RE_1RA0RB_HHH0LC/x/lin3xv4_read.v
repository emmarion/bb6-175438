From L3 Require lin3xt2_read lin3e786_switch lin3k_phi lin3e108_end lin3b1_jump lin3b2_rle lin3e0_fastphi lin3e12_place lin3e105_skel lin3e111_int lin3e111_marg lin3e123_tg lin3e17_val lin3e35_hcr lin3e42_fast lin3e525_tick lin3e573_order lin3e671_law lin3e707_cost lin3e707_train lin3e714_reserve lin3e714_step lin3e714_train lin3e718_object lin3e723_train lin3e723_intro lin3e734_frozen lin3e39_sz lin3e93_sweep lin3f23_read lin3f27_link lin3h97_link lin3i03_meter lin3i42_link lin3v13_slot lin3xe3_num lin3xe3_bottom lin3exi_bottom lin3e108_l1 lin3e24_law lin3e766_lean lin3xt2_walk lin3e9_unit.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e17_val lin3e20_zone lin3e51_sweepv lin3e35_hcr lin3e105_skel lin3e111_marg lin3e123_tg lin3e227_upper lin3e525_tick lin3e707_cost lin3e714_reserve lin3e714_step lin3e714_train lin3e718_object lin3e93_sweep lin3f10_guard lin3f23_read lin3f27_link lin3h97_link lin3i03_meter lin3i42_link.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 BQ.
Local Notation Lp := lin3k_phi.Lp.
(* lin3xv4_read (stage lin3xv4, CLASS A): THE MAIN REGISTER READS THE SLOT A LEANED VISIT LEFT, any slot (G,a,b): bare gap G, fee a or none, word b or none.  Register only: no level, no row, no base definition.
   lin3xt2_read.read_even is the case a = None (big gap: odd row dates); lin3exi_bottom.read_unit / read_three are the case G = six gap, a = Some fee in the child's register (even row dates).
   leadG           : the six gaps P..K+1, the gap 3D+12, the train of size K+1, the rest g = G-4D-12 (D = toll - price)
   slotRead a b    : what is asked of the rest, the fee and the word
   read_lean       : arrival (FE,3) at size q or (FV,3) at size S q; exit (FV,3) without a word, (F1,3) with one; growth P+5, 3P+9 (word), 2P+7 (fee), 4P+11 (fee and word); one margin level *)
Section Read.
Variables (P K:nat) (x:Z) (G:N).
Hypothesis Big : 976<=P.
Hypothesis Lo : (3*lin3e227_upper.tollL P-3*x<=8*4^Z.of_nat P+100*Z.of_nat P)%Z.
Hypothesis Hi : (100*x<=1066*4^Z.of_nat P)%Z.
Hypothesis KP : 1<=K<P.
Hypothesis Dk : (0<=lin3e108_end.UKg K-(lin3e108_end.UKg P-x))%Z.
Local Notation D := (tollL P-x)%Z.
Local Notation t := (Z.to_N (3*D+14)).
Local Notation leadU := (lin3exi_bottom.leadU P K x).
Local Notation tailGs := (lin3xt2_read.tailGs P K x).
Local Notation g := (Z.to_N (Z.of_N G-4*D-12)).
Hypothesis Gg : (p4 (P-10)<=Z.of_N G-4*D-12<=64*p4 (Pnx P))%Z.
Lemma rest_res : rN g=rN G.
Proof.
 pose proof (lin3f27_link.p4_nonneg (P-10)) as N0.
 unfold rN. apply Nat2Z.inj. rewrite !N_nat_Z,!N2Z.inj_mod,Z2N.id by lia. change (Z.of_N 4) with 4%Z.
 replace (Z.of_N G-4*D-12)%Z with (Z.of_N G+(-D-3)*4)%Z by ring. apply Z_mod_plus_full.
Qed.
Lemma shape a b T : trailRuns [sixGap P] (lin3xt2_walk.leanRearG P x G K a b T)=trailRuns leadU (runsA K (Some g) (runsA P a (runsB P b T))).
Proof. reflexivity. Qed.
Theorem read_leadG mg q s : rOK mg -> rOK (mg+1) -> Pnx P+36<=q -> q+3*P+12<=limit P -> lin3xt2_read.arrives P mg q s ->
 exists e,vobj s (OA (leadU++dtsN K) g)=Some e /\ margin (mg+1) (p4 (Pnx P)) KV 1 (q+P+5) (rN G) e.
Proof.
 intros R0 R1 Q Lim H. set (C:=Pnx P) in *.
 destruct (lin3exi_bottom.size_facts P Big) as (w & EW & Ew & Wp & _). destruct (lin3xt2_read.tail_ok P K x Big Lo Hi KP Dk) as (Fl & Ll & Lr).
 pose proof rest_res as Rg. pose proof (lin3xt2_read.low_k P K x Big Hi KP Dk) as KL.
 assert (Gv:Z.of_N g=(Z.of_N G-4*D-12)%Z) by (pose proof (lin3f27_link.p4_nonneg (P-10));rewrite Z2N.id;lia).
 rewrite <-Gv in Gg. rewrite <-Ew in Fl,Gg. fold C in Gg. set (gg:=g) in *. clearbody gg. clear Gv.
 assert (R:(1<=mg+1)%Z) by (unfold rOK in R1;lia).
 assert (Q64:64<=q) by (unfold C,Pnx in Q;lia).
 assert (Mono:(p4 P<=p4 C)%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;unfold C,Pnx;lia).
 assert (Y1:(64<=p4 C)%Z) by lia.
 assert (Cost:forall j,j<=3*P+12 -> (BQ (q+j)<=w)%Z).
 { intros j J. pose proof (lin3xe3_bottom.fine_cost P (q+j) ltac:(lia) ltac:(lia)). lia. }
 pose proof (limit_mono P C ltac:(unfold C,Pnx;lia)) as LC.
 pose proof (lin3exi_bottom.six_rng P P Big ltac:(lia) (le_n _)) as S1. rewrite <-Ew in S1.
 pose proof (Cost 0 ltac:(lia)) as C0. rewrite Nat.add_0_r in C0. pose proof (Cost 1 ltac:(lia)) as C1. rewrite Nat.add_1_r in C1.
 assert (Mk:exists a,vmk s (sixGap P)=Some a /\ margin (mg+1) (p4 C) KE 1 (S q) 2 a).
 { destruct H as [H|H];unfold stateG in H;cbn [fst snd fK sH] in H.
   - pose proof (lift_any mg (p4 P) C KE 1 q 3 s R0 (p4_nonneg P) ltac:(unfold C,Pnx in Q|-*;lia) H) as H1.
     destruct (lin3xe3_bottom.mark_any (mg+1) (p4 C) 1 q 3 s (sixGap P) R H1 ltac:(lia) Y1 Q64 ltac:(lia) ltac:(lia)) as (a & E & V).
     unfold sixGap in V. rewrite lin3e111_int.six_res in V. exists a. exact (conj E V).
   - pose proof (lift_any mg (p4 P) C KV 1 (S q) 3 s R0 (p4_nonneg P) ltac:(unfold C,Pnx in Q|-*;lia) H) as H1.
     destruct (lin3v13_slot.rejoin_any (mg+1) (p4 C) 1 (S q) s (sixGap P) R Y1 ltac:(lia) ltac:(lia) H1 ltac:(lia) ltac:(lia)) as (a & E & V).
     unfold sixGap in V. rewrite lin3e111_int.six_res in V. exists a. exact (conj E V). }
 destruct Mk as (a & E0 & H0).
 destruct (lin3exi_bottom.marks (mg+1) (p4 C) 1 w tailGs R Y1 ltac:(lia)
   ltac:(eapply Forall_impl;[|exact Fl];cbv beta;intros;lia) (S q) 2 a ltac:(lia) ltac:(intros j J;replace (S q+j) with (q+S j) by lia;apply Cost;lia) H0) as (s1 & E1 & H1).
 rewrite Ll,Lr in H1.
 destruct (scale_six (mg+1) C KE 1 K R ltac:(unfold C,Pnx;lia) ltac:(discriminate) ltac:(unfold C,Pnx;lia) (S q+(P-K+1)) s1 ltac:(lia) ltac:(lia) H1) as (s2 & E2 & H2).
 replace (S q+(P-K+1)+K) with (q+(P+2)) in H2 by lia. pose proof (Cost (P+2) ltac:(lia)) as C2.
 destruct (bank_end (mg+1) (p4 C) KE 1 (q+(P+2)) s2 gg KV 1 (3+(q+(P+2))) R ltac:(lia) Y1 ltac:(lia) ltac:(discriminate) H2 ltac:(lia) ltac:(lia) eq_refl) as (s3 & E3 & H3).
 rewrite Rg in H3. replace (3+(q+(P+2))) with (q+P+5) in H3 by lia.
 exists s3. split;[|exact H3]. unfold lin3exi_bottom.leadU. fold tailGs. change (lin3e108_l1.leanGs K (P-K-1) t) with tailGs. cbn [vobj app vtrain]. rewrite E0,vtrain_app,E1,E2. exact E3.
Qed.
(* the fee behind the rest: a second unit of size P *)
Theorem read_fee mg y q s : rOK (mg+1) -> (p4 P<=Z.of_N y<=64*p4 (Pnx P))%Z -> Pnx P+36<=q -> q+3*P+12<=limit P ->
 margin (mg+1) (p4 (Pnx P)) KV 1 (q+P+5) 2 s ->
 exists e,vobj s (OA ([]++dtsN P) y)=Some e /\ margin (mg+1) (p4 (Pnx P)) KV 1 (q+2*P+7) (rN y) e.
Proof.
 intros R1 [Ya Yb] Q Lim H3. set (C:=Pnx P) in *.
 destruct (lin3exi_bottom.size_facts P Big) as (w & EW & Ew & Wp & _).
 assert (R:(1<=mg+1)%Z) by (unfold rOK in R1;lia).
 assert (Mono:(p4 P<=p4 C)%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;unfold C,Pnx;lia).
 assert (Y1:(64<=p4 C)%Z) by lia.
 assert (Cost:forall j,j<=3*P+12 -> (BQ (q+j)<=w)%Z).
 { intros j J. pose proof (lin3xe3_bottom.fine_cost P (q+j) ltac:(lia) ltac:(lia)). lia. }
 pose proof (limit_mono P C ltac:(unfold C,Pnx;lia)) as LC.
 pose proof (lin3exi_bottom.six_rng P (P-1) Big ltac:(lia) ltac:(lia)) as S1. rewrite <-Ew in S1.
 pose proof (Cost (P+5) ltac:(lia)) as C3. replace (q+P+5) with (q+(P+5)) in H3 by lia.
 destruct (lin3xe3_bottom.rejoin_two (mg+1) (p4 C) 1 (q+(P+5)) s (sixGap (P-1)) R Y1 ltac:(lia) ltac:(lia) H3 ltac:(lia) ltac:(lia)) as (s4 & E4 & H4).
 unfold sixGap in H4. rewrite lin3e111_int.six_res in H4.
 destruct (scale_six (mg+1) C KE 1 (P-1) R ltac:(unfold C,Pnx;lia) ltac:(discriminate) ltac:(unfold C,Pnx;lia) (q+(P+5)) s4 ltac:(unfold C,Pnx in Q|-*;lia) ltac:(lia) H4) as (s5 & E5 & H5).
 replace (q+(P+5)+(P-1)) with (q+(2*P+4)) in H5 by lia. pose proof (Cost (2*P+4) ltac:(lia)) as C5.
 destruct (bank_end (mg+1) (p4 C) KE 1 (q+(2*P+4)) s5 y KV 1 (3+(q+(2*P+4))) R ltac:(lia) Y1 ltac:(lia) ltac:(discriminate) H5 ltac:(lia) ltac:(lia) eq_refl) as (s6 & E6 & H6).
 replace (3+(q+(2*P+4))) with (q+2*P+7) in H6 by lia.
 exists s6. split;[|exact H6]. replace P with (S (P-1)) at 1 by lia. cbn [vobj app dtsN vtrain]. unfold sixGap in E4. rewrite E4,E5. exact E6.
Qed.
Definition wordAt (r:nat) (b:option N) : Prop := match b with
 | None => r=3
 | Some sv => r=1 /\ lin3e723_intro.priceB P sv /\ lin3e39_sz.ChSz P /\ lin3e723_intro.residueB P sv=3 end.
Definition slotRead (a b:option N) : Prop := match a with
 | None => wordAt (rN G) b
 | Some y => rN G=2 /\ (p4 P<=Z.of_N y<=64*p4 (Pnx P))%Z /\ wordAt (rN y) b end.
Definition frontL (b:option N) : front := match b with None => FV | Some _ => F1 end.
Definition growL (a b:option N) : nat := match a with None => P+5 | Some _ => 2*P+7 end+match b with None => 0 | Some _ => 2*P+4 end.
Lemma word_end mg b r q s : rOK (mg+1) -> wordAt r b -> Pnx P<=q -> q+2*P+4<=limit P -> margin (mg+1) (p4 (Pnx P)) KV 1 q r s ->
 exists obj len e,StepM s obj len e /\ stateG (mg+1) (Pnx P) (frontL b,3) (q+match b with None => 0 | Some _ => 2*P+4 end) e /\ forall T,den (runsB P b T) 0inf=obj (den T 0inf).
Proof.
 intros R1 W Lq Lim M. destruct b as [sv|];cbn [wordAt frontL] in *.
 - destruct W as (-> & Pb & Ch & Rb). pose proof (limit_mono P (2*P+1) ltac:(lia)) as L2.
   assert (WE:lin3e723_train.wideEnough P q) by (unfold lin3e723_train.wideEnough,Pnx in *;lia).
   destruct (lin3e734_frozen.variable_B (mg+1) P q s sv ltac:(unfold rOK in R1;lia) Ch WE Pb M) as (f & X & F).
   rewrite Rb in F. do 2 eexists. exists f. split;[exact (vobjXM_ok _ _ _ X)|]. split;[exact F|]. intro T. rewrite frozen_view. reflexivity.
 - subst r. do 2 eexists. exists s. split;[exact (trainM_ok [] s s eq_refl)|]. split;[rewrite Nat.add_0_r;exact M|reflexivity].
Qed.
Theorem read_lean mg a b q s : rOK mg -> rOK (mg+1) -> slotRead a b -> Pnx P+36<=q -> q+4*P+12<=limit P -> lin3xt2_read.arrives P mg q s ->
 exists obj len e,StepM s obj len e /\ stateG (mg+1) (Pnx P) (frontL b,3) (q+growL a b) e /\
  forall T,den (trailRuns [sixGap P] (lin3xt2_walk.leanRearG P x G K a b T)) 0inf=obj (den T 0inf).
Proof.
 intros R0 R1 W Q Lim H. destruct (read_leadG mg q s R0 R1 Q ltac:(lia) H) as (e & O & M).
 destruct a as [y|];cbn [slotRead growL] in *.
 - destruct W as (Rg & Yr & Wb). rewrite Rg in M.
   destruct (read_fee mg y q e R1 Yr Q ltac:(lia) M) as (f & O2 & M2).
   destruct (word_end mg b (rN y) (q+2*P+7) f R1 Wb ltac:(lia) ltac:(lia) M2) as (o3 & l3 & e3 & Run & At & Dn).
   do 2 eexists. exists e3. split;[exact (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ O) (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ O2) Run))|].
   split;[unfold growL;replace (q+(2*P+7+match b with None => 0 | Some _ => 2*P+4 end)) with (q+2*P+7+match b with None => 0 | Some _ => 2*P+4 end) by lia;exact At|].
   intro T. rewrite shape,(view_unit leadU K g _ ltac:(lia)).
   change (runsA P (Some y) (runsB P b T)) with (trailRuns [] (runsA P (Some y) (runsB P b T))).
   rewrite (view_unit [] P y _ ltac:(lia)),Dn. reflexivity.
 - destruct (word_end mg b (rN G) (q+P+5) e R1 W ltac:(lia) ltac:(lia) M) as (o3 & l3 & e3 & Run & At & Dn).
   do 2 eexists. exists e3. split;[exact (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ O) Run)|].
   split;[unfold growL;replace (q+(P+5+match b with None => 0 | Some _ => 2*P+4 end)) with (q+P+5+match b with None => 0 | Some _ => 2*P+4 end) by lia;exact At|].
   intro T. rewrite shape,(view_unit leadU K g _ ltac:(lia)). cbn [runsA]. rewrite Dn. reflexivity.
Qed.
End Read.
