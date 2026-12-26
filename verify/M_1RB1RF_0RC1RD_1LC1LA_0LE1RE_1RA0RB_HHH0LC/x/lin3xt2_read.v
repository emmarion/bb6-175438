(* lin3xt2_read (part law, MISSING ROOT at an EVEN date): THE READING of the lean rear, any drop scale K, any big slot gap G, contact AP < x <= 10.66 X (X = 4^P).
   No fee behind the rest gap.  No word (C = 0 mod 4): front FV, size + P+5.  A word (C = 2 mod 4): front F1, size + 3P+9.
   The register may arrive with front FE at size q or with front FV at size S q (the two ends of lin3v13_scan.rewind_v), and both are read alike.
   Twin of lin3exi_bottom.read_unit (odd dates: the fee behind the rest gap) and of lin3x29_debris.bottom_lean (the line, K = P-1 only). *)
From L3 Require lin3e786_switch lin3k_phi lin3e108_end lin3b1_jump lin3b2_rle lin3e0_fastphi lin3e12_place lin3e105_skel lin3e111_int lin3e111_marg lin3e123_tg lin3e17_val lin3e35_hcr lin3e42_fast lin3e525_tick lin3e573_order lin3e671_law lin3e707_cost lin3e707_train lin3e714_reserve lin3e714_step lin3e714_train lin3e718_object lin3e723_train lin3e723_intro lin3e734_frozen lin3e39_sz lin3e93_sweep lin3f23_read lin3f27_link lin3h97_link lin3i03_meter lin3i42_link lin3v13_slot lin3xe3_num lin3xe3_bottom lin3exi_bottom lin3e108_l1 lin3e24_law lin3e766_lean lin3xt2_walk lin3e9_unit.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e17_val lin3e20_zone lin3e51_sweepv lin3e35_hcr lin3e105_skel lin3e111_marg lin3e123_tg lin3e227_upper lin3e525_tick lin3e707_cost lin3e714_reserve lin3e714_step lin3e714_train lin3e718_object lin3e93_sweep lin3f10_guard lin3f23_read lin3f27_link lin3h97_link lin3i03_meter lin3i42_link.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 BQ.
Local Notation Lp := lin3k_phi.Lp.
Local Notation endRes := lin3exi_bottom.endRes.
Section Read.
Variables (P K:nat) (x:Z).
Hypothesis Big : 976<=P.
Hypothesis Lo : (3*lin3e227_upper.tollL P-3*x<=8*4^Z.of_nat P+100*Z.of_nat P)%Z.
Hypothesis Hi : (100*x<=1066*4^Z.of_nat P)%Z.
Hypothesis KP : 1<=K<P.
Hypothesis Dk : (0<=lin3e108_end.UKg K-(lin3e108_end.UKg P-x))%Z.
Local Notation D := (tollL P-x)%Z.
Local Notation t := (Z.to_N (3*D+14)).
Local Notation leadU := (lin3exi_bottom.leadU P K x).
Definition tailGs : list N := lin3e108_l1.leanGs K (P-K-1) t.
Lemma low_k : P<=K+5.
Proof. exact (lin3exi_bottom.k_low P K x Big Hi KP Dk). Qed.
Lemma tail_ok : Forall (fun h=>(p4 (P-10)<=Z.of_N h<=64*p4 P)%Z) tailGs /\ length tailGs=P-K+1 /\ (forall b,endRes b tailGs=2).
Proof.
 pose proof low_k as KL. destruct (lin3exi_bottom.size_facts P Big) as (w & E & Ew & Wp & T1 & T2 & _). rewrite <-p4_eq in Lo,Hi.
 unfold tailGs,lin3e108_l1.leanGs. split;[|split].
 - apply Forall_app. split.
   + rewrite Forall_map. apply Forall_rev. unfold lin3e24_law.frB. rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I.
     replace (N.of_nat (6*Lp (K+i)+2)-2)%N with (sixGap (K+i)) by (rewrite <-lin3xe3_bottom.six_as;lia). exact (lin3exi_bottom.six_rng P (K+i) Big ltac:(lia) ltac:(lia)).
   + constructor;[rewrite <-Ew;lia|]. constructor;[|constructor]. rewrite lin3xe3_bottom.six_as. exact (lin3exi_bottom.six_rng P K Big ltac:(lia) ltac:(lia)).
 - rewrite length_app,length_map,length_rev. unfold lin3e24_law.frB. rewrite length_map,length_seq. cbn [length]. lia.
 - intro b. rewrite (app_assoc _ [_] [_]:_ ++ [(t-2)%N;N.of_nat (6*Lp K)]=_). rewrite lin3exi_bottom.endRes_snoc,lin3xe3_bottom.six_as. exact (lin3e111_int.six_res K).
Qed.
Variable (G:N).
Hypothesis KRb : (4^Z.of_nat P<=lin3e9_unit.KR P)%Z.
Hypothesis Gl : (lin3e9_unit.KR P+tollL P<=Z.of_N G)%Z.
Hypothesis Gh : (Z.of_N G<=64*p4 (Pnx P))%Z.
Local Notation g := (Z.to_N (Z.of_N G-4*D-12)).
Lemma rest_even : (p4 (P-10)<=Z.of_N g<=64*p4 (Pnx P))%Z /\ rN g=rN G.
Proof.
 destruct (lin3exi_bottom.size_facts P Big) as (w & E & Ew & Wp & T1 & T2 & S0). rewrite <-p4_eq in Lo,Hi,KRb. rewrite <-Ew.
 split;[lia|]. unfold rN. apply Nat2Z.inj. rewrite !N_nat_Z,!N2Z.inj_mod,Z2N.id by lia. change (Z.of_N 4) with 4%Z.
 replace (Z.of_N G-4*D-12)%Z with (Z.of_N G+(-D-3)*4)%Z by ring. apply Z_mod_plus_full.
Qed.
Lemma shape_even b T : trailRuns [sixGap P] (lin3xt2_walk.leanRearG P x G K None b T)=trailRuns leadU (runsA K (Some g) (runsB P b T)).
Proof. reflexivity. Qed.
(* the register arrives before the first six gap *)
Definition arrives mg q s : Prop := stateG mg P (FE,3) q s \/ stateG mg P (FV,3) (S q) s.
Theorem read_lead mg q s : rOK mg -> rOK (mg+1) -> Pnx P+36<=q -> q+3*P+12<=limit P -> arrives mg q s ->
 exists e,vobj s (OA (leadU++dtsN K) g)=Some e /\ margin (mg+1) (p4 (Pnx P)) KV 1 (q+P+5) (rN G) e.
Proof.
 intros R0 R1 Q Lim H. set (C:=Pnx P) in *.
 destruct (lin3exi_bottom.size_facts P Big) as (w & EW & Ew & Wp & _). destruct tail_ok as (Fl & Ll & Lr). destruct rest_even as (Gg & Rg). pose proof low_k as KL.
 rewrite <-Ew in Fl,Gg. fold C in Gg. set (gg:=g) in *.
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
 exists s3. split;[|exact H3]. unfold lin3exi_bottom.leadU. fold tailGs. cbn [vobj app vtrain]. rewrite E0,vtrain_app,E1,E2. exact E3.
Qed.
(* what may stand behind the rest gap: nothing (front FV), or the saved word (front F1) *)
Definition wordOK (b:option N) : Prop := match b with
 | None => rN G=3
 | Some sv => rN G=1 /\ lin3e723_intro.priceB P sv /\ lin3e39_sz.ChSz P /\ lin3e723_intro.residueB P sv=3 end.
Definition frontE (b:option N) : front := match b with None => FV | Some _ => F1 end.
Definition growE (b:option N) : nat := match b with None => P+5 | Some _ => 3*P+9 end.
Theorem read_even mg b q s : rOK mg -> rOK (mg+1) -> wordOK b -> Pnx P+36<=q -> q+3*P+12<=limit P -> arrives mg q s ->
 exists obj len e,StepM s obj len e /\ stateG (mg+1) (Pnx P) (frontE b,3) (q+growE b) e /\
  forall T,den (trailRuns [sixGap P] (lin3xt2_walk.leanRearG P x G K None b T)) 0inf=obj (den T 0inf).
Proof.
 intros R0 R1 W Q Lim H. destruct (read_lead mg q s R0 R1 Q Lim H) as (e & O & M). destruct b as [sv|];cbn [wordOK frontE growE] in *.
 - destruct W as (Rg & Pb & Ch & Rb). rewrite Rg in M.
   pose proof (limit_mono P (2*P+1) ltac:(lia)) as L2.
   assert (WE:lin3e723_train.wideEnough P (q+P+5)) by (unfold lin3e723_train.wideEnough;lia).
   destruct (lin3e734_frozen.variable_B (mg+1) P (q+P+5) e sv ltac:(unfold rOK in R1;lia) Ch WE Pb M) as (f & X & F).
   rewrite Rb in F. do 2 eexists. exists f.
   split;[exact (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ O) (vobjXM_ok _ _ _ X))|].
   split;[unfold stateG;cbn [fst snd fK sH];replace (q+(3*P+9)) with (q+P+5+PEof P) by (unfold PEof;lia);exact F|].
   intro T. rewrite shape_even,(view_unit leadU K g _ ltac:(lia)),frozen_view. reflexivity.
 - rewrite W in M. do 2 eexists. exists e. split;[exact (fullM_motion _ _ _ _ O)|].
   split;[unfold stateG;cbn [fst snd fK sH];replace (q+(P+5)) with (q+P+5) by lia;exact M|].
   intro T. rewrite shape_even. exact (view_unit leadU K g T ltac:(lia)).
Qed.
End Read.
