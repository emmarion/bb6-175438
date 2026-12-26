(* lin3xz1_read1 (stage lin3xz1; written by work/lin3xz1/gen1.py from lin3ya8_z_xv4_read): THE SLOT OF A MISSED (LEANING) ROW READ FROM THE FRONT F1 (K1, head 0).
   read_lead1 : the six gap, the drop and its train, the gap g: K1 -> KE.   read_fee1, word_end1 : fee and older word behind KE.
   read_lean1 : the whole slot; exit front front1 (None,None -> FE; fee -> FV; word, both -> F1).  Needed when no layer lies between the saved gaps and the slot (date + 1 = last date). *)
From L3 Require lin3ya8_z_xv4_read lin3xs6_z_v11_tie lin3f23_bottom.
From L3 Require lin3xt2_read lin3ya8_z_xt2_read lin3k_phi lin3e108_end lin3e111_int lin3e723_train lin3e723_intro lin3xs6_z_e734_frozen lin3e39_sz lin3f27_link lin3xs6_z_v13_slot lin3xe3_bottom lin3xs6_z_xe3_bottom lin3exi_bottom lin3ya8_z_exi_bottom lin3e108_l1 lin3xt2_walk.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e17_val lin3e20_zone lin3e51_sweepv lin3e35_hcr lin3e105_skel lin3e111_marg lin3e123_tg lin3e227_upper lin3e525_tick lin3e707_cost lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e718_object lin3e93_sweep lin3f10_guard lin3xs6_z_f10_guard lin3f23_read lin3xs6_z_f23_read lin3f27_link lin3xs6_z_f27_link lin3h97_link lin3xs6_z_h97_link lin3i03_meter lin3i42_link lin3xs6_z_i42_link.
Import ListNotations.
From L3 Require Import lin3xv4_read.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 BQ.
Local Notation Lp := lin3k_phi.Lp.
Local Notation endRes := lin3exi_bottom.endRes.
Local Notation slotRead := lin3ya8_z_xv4_read.slotRead.
Local Notation wordAt := lin3ya8_z_xv4_read.wordAt.
Lemma marks_K1 r X V gs : (1<=r)%Z -> (64<=X)%Z -> (V<=X)%Z -> Forall (fun g=>(V<=Z.of_N g<=64*X)%Z) gs ->
 forall q b s,64<=q -> (forall j,j<=length gs -> (BQ (q+j)<=V)%Z) -> margin r X K1 0 q b s ->
 exists d,vtrain s gs=Some d /\ margin r X K1 0 (q+length gs) (endRes b gs) d.
Proof.
 intros R Y VX F. induction F as [|g gs Hg F IH];intros q b s Q Co M.
 - exists s. split;[reflexivity|]. cbn [length endRes]. rewrite Nat.add_0_r. exact M.
 - pose proof (Co 0 ltac:(lia)) as C0. rewrite Nat.add_0_r in C0.
   assert (Z0:(mkGc K1 b q<=Z.of_N g)%Z) by (pose proof (BQ_ge q);unfold mkGc;destruct b as [|[|[|[|[|b]]]]];lia).
   destruct (bank_marker r X K1 0 q b s g R ltac:(lia) Y Q ltac:(discriminate) M Z0 ltac:(lia)) as (d & E & D).
   destruct (IH (S q) (rN g) d ltac:(lia) ltac:(intros j J;replace (S q+j) with (q+S j) by lia;apply Co;cbn [length];lia) D) as (e & E1 & D1).
   exists e. cbn [vtrain length endRes]. rewrite E. split;[exact E1|]. replace (q+S (length gs)) with (S q+length gs) by lia. exact D1.
Qed.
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
Theorem read_lead1 mg q s : rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+3*P+12<=limit P -> stateG mg P (F1,3) q s ->
 exists e,vobj s (OA (leadU++dtsN K) g)=Some e /\ margin (mg+1) (p4 (Pnx P)) KE 1 (q+P+4) (rN G) e.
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
 assert (Mk:exists a,vmk s (sixGap P)=Some a /\ margin (mg+1) (p4 C) K1 0 (S q) 2 a).
 { unfold stateG in H;cbn [fst snd fK sH] in H.
   pose proof (lift_any mg (p4 P) C K1 0 q 3 s R0 (p4_nonneg P) ltac:(unfold C,Pnx in Q|-*;lia) H) as H1.
   destruct (bank_marker (mg+1) (p4 C) K1 0 q 3 s (sixGap P) R ltac:(lia) Y1 Q64 ltac:(discriminate) H1 ltac:(cbn [mkGc];lia) ltac:(lia)) as (a & E & V).
   unfold sixGap in V. rewrite lin3e111_int.six_res in V. exists a. exact (conj E V). }
 destruct Mk as (a & E0 & H0).
 destruct (marks_K1 (mg+1) (p4 C) w tailGs R Y1 ltac:(lia)
   ltac:(eapply Forall_impl;[|exact Fl];cbv beta;intros;lia) (S q) 2 a ltac:(lia) ltac:(intros j J;replace (S q+j) with (q+S j) by lia;apply Cost;lia) H0) as (s1 & E1 & H1).
 rewrite Ll,Lr in H1.
 destruct (scale_six (mg+1) C K1 0 K R ltac:(unfold C,Pnx;lia) ltac:(discriminate) ltac:(unfold C,Pnx;lia) (S q+(P-K+1)) s1 ltac:(lia) ltac:(lia) H1) as (s2 & E2 & H2).
 replace (S q+(P-K+1)+K) with (q+(P+2)) in H2 by lia. pose proof (Cost (P+2) ltac:(lia)) as C2.
 destruct (bank_end (mg+1) (p4 C) K1 0 (q+(P+2)) s2 gg KE 1 (2+(q+(P+2))) R ltac:(lia) Y1 ltac:(lia) ltac:(discriminate) H2 ltac:(lia) ltac:(lia) eq_refl) as (s3 & E3 & H3).
 rewrite Rg in H3. replace (2+(q+(P+2))) with (q+P+4) in H3 by lia.
 exists s3. split;[|exact H3]. unfold lin3exi_bottom.leadU. fold tailGs. change (lin3e108_l1.leanGs K (P-K-1) t) with tailGs. cbn [vobj app vtrain]. rewrite E0,vtrain_app,E1,E2. exact E3.
Qed.
(* the fee's train behind a register on KE *)
Theorem read_fee1 mg y q s : rOK (mg+1) -> (p4 P<=Z.of_N y<=64*p4 (Pnx P))%Z -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+3*P+12<=limit P ->
 margin (mg+1) (p4 (Pnx P)) KE 1 (q+P+4) 2 s ->
 exists e,vobj s (OA ([]++dtsN P) y)=Some e /\ margin (mg+1) (p4 (Pnx P)) KV 1 (q+2*P+7) (rN y) e.
Proof.
 intros R1 [Ya Yb] Q Lim H4. set (C:=Pnx P) in *.
 destruct (lin3exi_bottom.size_facts P Big) as (w & EW & Ew & Wp & _).
 assert (R:(1<=mg+1)%Z) by (unfold rOK in R1;lia).
 assert (Mono:(p4 P<=p4 C)%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;unfold C,Pnx;lia).
 assert (Y1:(64<=p4 C)%Z) by lia.
 assert (Cost:forall j,j<=3*P+12 -> (BQ (q+j)<=w)%Z).
 { intros j J. pose proof (lin3xe3_bottom.fine_cost P (q+j) ltac:(lia) ltac:(lia)). lia. }
 pose proof (limit_mono P C ltac:(unfold C,Pnx;lia)) as LC.
 replace (q+P+4) with (q+(P+4)) in H4 by lia.
 destruct (scale_six (mg+1) C KE 1 P R ltac:(unfold C,Pnx;lia) ltac:(discriminate) ltac:(unfold C,Pnx;lia) (q+(P+4)) s ltac:(unfold C,Pnx in Q|-*;lia) ltac:(lia) H4) as (s5 & E5 & H5).
 replace (q+(P+4)+P) with (q+(2*P+4)) in H5 by lia. pose proof (Cost (2*P+4) ltac:(lia)) as C5.
 destruct (bank_end (mg+1) (p4 C) KE 1 (q+(2*P+4)) s5 y KV 1 (3+(q+(2*P+4))) R ltac:(lia) Y1 ltac:(lia) ltac:(discriminate) H5 ltac:(lia) ltac:(lia) eq_refl) as (s6 & E6 & H6).
 replace (3+(q+(2*P+4))) with (q+2*P+7) in H6 by lia.
 exists s6. split;[|exact H6]. cbn [vobj app]. rewrite E5. exact E6.
Qed.
Definition front1 (a b:option N) : front := match a,b with None,None => FE | Some _,None => FV | _,_ => F1 end.
Lemma word_end1 mg b r q s : 128<=P -> P mod 4=0 -> rOK (mg+1) -> wordAt P r b -> Z.to_nat (mg+1-536870912)+(Pnx P+36)<=q -> q+2*P+8<=limit P -> margin (mg+1) (p4 (Pnx P)) KE 1 q r s ->
 exists obj len e,StepM s obj len e /\ stateG (mg+1) (Pnx P) (match b with None => FE | Some _ => F1 end,3) (q+match b with None => 0 | Some _ => 2*P+6 end) e /\ forall T,den (runsB P b T) 0inf=obj (den T 0inf).
Proof.
 intros L D4 R1 W Lq Lim M. destruct b as [sv|];cbn [lin3ya8_z_xv4_read.wordAt] in *.
 - destruct W as (-> & Pb & Ch & Rb).
   destruct (lin3xs6_z_v11_tie.word_from_E (mg+1) P sv q s R1 L D4 Pb Ch Rb Lq Lim M) as (f & X & F).
   do 2 eexists. exists f. split;[exact (vitemVM_ok _ _ _ X)|]. split;[replace (q+(2*P+6)) with (q+2*P+6) by lia;exact F|]. intro T. rewrite lin3f23_bottom.frozen_rear. reflexivity.
 - subst r. do 2 eexists. exists s. split;[exact (trainM_ok [] s s eq_refl)|]. split;[rewrite Nat.add_0_r;exact M|reflexivity].
Qed.
Definition grow1 (a b:option N) : nat := match a,b with None,None => P+4 | None,Some _ => 3*P+10 | Some _,None => 2*P+7 | Some _,Some _ => 4*P+11 end.
Theorem read_lean1 mg a b q s : P mod 4=0 -> rOK mg -> rOK (mg+1) -> slotRead P G a b -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+4*P+13<=limit P -> stateG mg P (F1,3) q s ->
 exists obj len e,StepM s obj len e /\ stateG (mg+1) (Pnx P) (front1 a b,3) (q+grow1 a b) e /\
  forall T,den (trailRuns [sixGap P] (lin3xt2_walk.leanRearG P x G K a b T)) 0inf=obj (den T 0inf).
Proof.
 intros D4 R0 R1 W Q Lim H. destruct (read_lead1 mg q s R0 R1 Q ltac:(lia) H) as (e & O & M).
 destruct a as [y|];cbn [lin3ya8_z_xv4_read.slotRead] in *.
 - destruct W as (Rg & Yr & Wb). rewrite Rg in M.
   destruct (read_fee1 mg y q e R1 Yr Q ltac:(lia) M) as (f & O2 & M2).
   destruct (lin3ya8_z_xv4_read.word_end P K G Big KP mg b (rN y) (q+2*P+7) f R1 Wb ltac:(lia) ltac:(lia) M2) as (o3 & l3 & e3 & Run & At & Dn).
   do 2 eexists. exists e3. split;[exact (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ O) (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ O2) Run))|].
   split;[destruct b;cbn [front1 grow1 lin3xv4_read.frontL] in *;match goal with |- stateG _ _ _ ?a _ => match type of At with stateG _ _ _ ?b _ => replace a with b by lia end end;exact At|].
   intro T. rewrite (lin3ya8_z_xv4_read.shape P K x G),(view_unit leadU K g _ ltac:(lia)).
   change (runsA P (Some y) (runsB P b T)) with (trailRuns [] (runsA P (Some y) (runsB P b T))).
   rewrite (view_unit [] P y _ ltac:(lia)),Dn. reflexivity.
 - destruct (word_end1 mg b (rN G) (q+P+4) e ltac:(lia) D4 R1 W ltac:(lia) ltac:(lia) M) as (o3 & l3 & e3 & Run & At & Dn).
   do 2 eexists. exists e3. split;[exact (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ O) Run)|].
   split;[destruct b;cbn [front1 grow1] in *;match goal with |- stateG _ _ _ ?a _ => match type of At with stateG _ _ _ ?b _ => replace a with b by lia end end;exact At|].
   intro T. rewrite (lin3ya8_z_xv4_read.shape P K x G),(view_unit leadU K g _ ltac:(lia)). cbn [runsA]. rewrite Dn. reflexivity.
Qed.
End Read.
