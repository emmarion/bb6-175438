(* lin3xz4_read (stage lin3xz4): THE LEAN REAR OF A ROW READ WITH THE FLOOR f (lin3xx3_fit.floorOK) IN PLACE OF 4^(P-10): lin3ya8_z_xv4_read.read_leadG / read_lean with
     100 x <= 1066 X  replaced by  x + 8 L_f <= toll, 867 X <= 100 x.  The markers of the lean train come from lin3xx3_fall.lead_fit (lin3xx4_read did the same for the root).  Any slot fields (a, b).
   slot_leanF : in the form lin3xx7_law.slotRead.  No row, no level, no route. *)
From L3 Require lin3xx7_law lin3xv4_read lin3xt2_read lin3ya8_z_xv4_read lin3ya8_z_xt2_read lin3ya8_z_xu3_core lin3xx3_fit lin3xx3_fall lin3e38_sz lin3k_phi lin3e108_end lin3e111_int lin3e723_train lin3e723_intro lin3xs6_z_e734_frozen lin3e39_sz lin3xs6_z_v13_slot lin3xe3_bottom lin3xs6_z_xe3_bottom lin3exi_bottom lin3ya8_z_exi_bottom lin3e108_l1 lin3e24_law lin3xt2_walk lin3e9_unit.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e17_val lin3e20_zone lin3e51_sweepv lin3e35_hcr lin3e105_skel lin3e111_marg lin3e123_tg lin3e227_upper lin3e525_tick lin3e707_cost lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e718_object lin3e93_sweep lin3f10_guard lin3xs6_z_f10_guard lin3f23_read lin3xs6_z_f23_read lin3f27_link lin3xs6_z_f27_link lin3h97_link lin3xs6_z_h97_link lin3i03_meter lin3i42_link lin3xs6_z_i42_link.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 BQ.
Local Notation Lp := lin3k_phi.Lp.
Local Notation endRes := lin3exi_bottom.endRes.
Section Read.
Variables (P f K:nat) (x:Z) (G:N).
Hypothesis Fo : lin3xx3_fit.floorOK P f.
Hypothesis Rg0 : lin3e38_sz.RegSz P.
Hypothesis Big : 976<=P.
Hypothesis Hi : (867*4^Z.of_nat P<=100*x)%Z.
Hypothesis HiF : (x+8*Z.of_N (lin3b1_jump.LpN f)<=tollL P)%Z.
Hypothesis KP : 1<=K<P.
Hypothesis Dk : (0<=lin3e108_end.UKg K-(lin3e108_end.UKg P-x))%Z.
Local Notation D := (tollL P-x)%Z.
Local Notation t := (Z.to_N (3*D+14)).
Local Notation leadU := (lin3exi_bottom.leadU P K x).
Local Notation tailGs := (lin3xt2_read.tailGs P K x).
Local Notation g := (Z.to_N (Z.of_N G-4*D-12)).
Hypothesis Gg0 : (p4 (P-10)<=Z.of_N G-4*D-12<=64*p4 (Pnx P))%Z.
Lemma tail_ok : Forall (fun h=>(p4 f<=Z.of_N h<=64*p4 (Pnx P))%Z) (sixGap P::tailGs) /\ length tailGs=P-K+1 /\ (forall b,endRes b tailGs=2).
Proof.
 destruct (lin3xx3_fall.lead_fit P f K x Fo Rg0 Hi HiF KP Dk) as (Fl & _ & _). split;[exact Fl|].
 unfold lin3xt2_read.tailGs,lin3e108_l1.leanGs. split.
 - rewrite length_app,length_map,length_rev. unfold lin3e24_law.frB. rewrite length_map,length_seq. cbn [length]. lia.
 - intro b. rewrite (app_assoc _ [_] [_]:_ ++ [(t-2)%N;N.of_nat (6*Lp K)]=_). rewrite lin3exi_bottom.endRes_snoc,lin3xe3_bottom.six_as. exact (lin3e111_int.six_res K).
Qed.
Lemma rest_low : (p4 f<=Z.of_N g<=64*p4 (Pnx P))%Z.
Proof.
 pose proof (p4_nonneg (P-10)) as N0. pose proof Fo as (_ & _ & F2 & _). pose proof (Nat.Div0.mul_div_le P 2) as H2.
 assert (M:(p4 f<=p4 (P-10))%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;lia). rewrite Z2N.id by lia. lia.
Qed.
Lemma rest_res : rN g=rN G.
Proof.
 pose proof (p4_nonneg (P-10)) as N0.
 unfold rN. apply Nat2Z.inj. rewrite !N_nat_Z,!N2Z.inj_mod,Z2N.id by lia. change (Z.of_N 4) with 4%Z.
 replace (Z.of_N G-4*D-12)%Z with (Z.of_N G+(-D-3)*4)%Z by ring. apply Z_mod_plus_full.
Qed.
Lemma shape a b T : trailRuns [sixGap P] (lin3xt2_walk.leanRearG P x G K a b T)=trailRuns leadU (runsA K (Some g) (runsA P a (runsB P b T))).
Proof. reflexivity. Qed.
Theorem read_leadF mg q s : rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+3*P+12<=limit P -> lin3ya8_z_xt2_read.arrives P mg q s ->
 exists e,vobj s (OA (leadU++dtsN K) g)=Some e /\ margin (mg+1) (p4 (Pnx P)) KV 1 (q+P+5) (rN G) e.
Proof.
 intros R0 R1 Q Lim H. set (C:=Pnx P) in *.
 destruct tail_ok as (Fl0 & Ll & Lr). pose proof (Forall_inv Fl0) as S1. pose proof (Forall_inv_tail Fl0) as Fl. pose proof rest_low as Gg. pose proof rest_res as Rg. pose proof (lin3xx3_fit.floor_le P f Fo) as FL.
 fold C in Gg,S1,Fl. set (gg:=g) in *. set (w:=p4 f) in *. assert (W0:(0<=w)%Z) by (unfold w;apply p4_nonneg).
 assert (R:(1<=mg+1)%Z) by (unfold rOK in R1;lia).
 assert (Q64:64<=q) by (unfold C,Pnx in Q;lia).
 assert (Mono:(p4 P<=p4 C)%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;unfold C,Pnx;lia).
 assert (Y1:(64<=p4 C)%Z) by exact (lin3e714_train.big_price C ltac:(unfold C,Pnx;lia)).
 assert (Cost:forall j,j<=3*P+12 -> (BQ (q+j)<=w)%Z).
 { intros j J. exact (lin3xx3_fit.cost_f P f (q+j) Fo ltac:(lia)). }
 pose proof (limit_mono P C ltac:(unfold C,Pnx;lia)) as LC.
 pose proof (Cost 0 ltac:(lia)) as C0. rewrite Nat.add_0_r in C0. pose proof (Cost 1 ltac:(lia)) as C1. rewrite Nat.add_1_r in C1.
 assert (Mk:exists a,vmk s (sixGap P)=Some a /\ margin (mg+1) (p4 C) KE 1 (S q) 2 a).
 { destruct H as [H|H];unfold stateG in H;cbn [fst snd fK sH] in H.
   - pose proof (lift_any mg (p4 P) C KE 1 q 3 s R0 (p4_nonneg P) ltac:(unfold C,Pnx in Q|-*;lia) H) as H1.
     destruct (lin3xs6_z_xe3_bottom.mark_any (mg+1) (p4 C) 1 q 3 s (sixGap P) R H1 ltac:(lia) Y1 Q64 ltac:(lia) ltac:(lia)) as (a & E & V).
     unfold sixGap in V. rewrite lin3e111_int.six_res in V. exists a. exact (conj E V).
   - pose proof (lift_any mg (p4 P) C KV 1 (S q) 3 s R0 (p4_nonneg P) ltac:(unfold C,Pnx in Q|-*;lia) H) as H1.
     destruct (lin3xs6_z_v13_slot.rejoin_any (mg+1) (p4 C) 1 (S q) s (sixGap P) R Y1 ltac:(lia) ltac:(lia) H1 ltac:(lia) ltac:(lia)) as (a & E & V).
     unfold sixGap in V. rewrite lin3e111_int.six_res in V. exists a. exact (conj E V). }
 destruct Mk as (a & E0 & H0).
 destruct (lin3ya8_z_exi_bottom.marks (mg+1) (p4 C) 1 w tailGs R Y1 ltac:(lia)
   Fl (S q) 2 a ltac:(lia) ltac:(intros j J;replace (S q+j) with (q+S j) by lia;apply Cost;lia) H0) as (s1 & E1 & H1).
 rewrite Ll,Lr in H1.
 destruct (scale_six (mg+1) C KE 1 K R ltac:(unfold C,Pnx;lia) ltac:(discriminate) ltac:(unfold C,Pnx;lia) (S q+(P-K+1)) s1 ltac:(lia) ltac:(lia) H1) as (s2 & E2 & H2).
 replace (S q+(P-K+1)+K) with (q+(P+2)) in H2 by lia. pose proof (Cost (P+2) ltac:(lia)) as C2.
 destruct (bank_end (mg+1) (p4 C) KE 1 (q+(P+2)) s2 gg KV 1 (3+(q+(P+2))) R ltac:(lia) Y1 ltac:(lia) ltac:(discriminate) H2 ltac:(lia) ltac:(lia) eq_refl) as (s3 & E3 & H3).
 rewrite Rg in H3. replace (3+(q+(P+2))) with (q+P+5) in H3 by lia.
 exists s3. split;[|exact H3]. unfold lin3exi_bottom.leadU. fold tailGs. cbn [vobj app vtrain]. rewrite E0,vtrain_app,E1,E2. exact E3.
Qed.
Theorem read_leanF mg a b q s : rOK mg -> rOK (mg+1) -> lin3ya8_z_xv4_read.slotRead P G a b -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+4*P+12<=limit P -> lin3ya8_z_xt2_read.arrives P mg q s ->
 exists obj len e,StepM s obj len e /\ stateG (mg+1) (Pnx P) (lin3xv4_read.frontL b,3) (q+lin3ya8_z_xv4_read.growL P a b) e /\
  forall T,den (trailRuns [sixGap P] (lin3xt2_walk.leanRearG P x G K a b T)) 0inf=obj (den T 0inf).
Proof.
 intros R0 R1 W Q Lim H. destruct (read_leadF mg q s R0 R1 Q ltac:(lia) H) as (e & O & M).
 destruct a as [y|];cbn [lin3ya8_z_xv4_read.slotRead lin3ya8_z_xv4_read.growL] in *.
 - destruct W as (Rg & Yr & Wb). rewrite Rg in M.
   destruct (lin3ya8_z_xv4_read.read_fee P K G Big KP mg y q e R1 Yr Q ltac:(lia) M) as (f0 & O2 & M2).
   destruct (lin3ya8_z_xv4_read.word_end P K G Big KP mg b (rN y) (q+2*P+7) f0 R1 Wb ltac:(lia) ltac:(lia) M2) as (o3 & l3 & e3 & Run & At & Dn).
   do 2 eexists. exists e3. split;[exact (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ O) (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ O2) Run))|].
   split;[unfold lin3ya8_z_xv4_read.growL;replace (q+(2*P+7+match b with None => 0 | Some _ => 2*P+4 end)) with (q+2*P+7+match b with None => 0 | Some _ => 2*P+4 end) by lia;exact At|].
   intro T. rewrite shape,(view_unit leadU K g _ ltac:(lia)).
   change (runsA P (Some y) (runsB P b T)) with (trailRuns [] (runsA P (Some y) (runsB P b T))).
   rewrite (view_unit [] P y _ ltac:(lia)),Dn. reflexivity.
 - destruct (lin3ya8_z_xv4_read.word_end P K G Big KP mg b (rN G) (q+P+5) e R1 W ltac:(lia) ltac:(lia) M) as (o3 & l3 & e3 & Run & At & Dn).
   do 2 eexists. exists e3. split;[exact (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ O) Run)|].
   split;[unfold lin3ya8_z_xv4_read.growL;replace (q+(P+5+match b with None => 0 | Some _ => 2*P+4 end)) with (q+P+5+match b with None => 0 | Some _ => 2*P+4 end) by lia;exact At|].
   intro T. rewrite shape,(view_unit leadU K g _ ltac:(lia)). cbn [runsA]. rewrite Dn. reflexivity.
Qed.
(* in the form the row laws ask (lin3xx7_law.slotRead) *)
Theorem slot_leanF mg a b : rOK mg -> rOK (mg+1) -> lin3ya8_z_xv4_read.slotRead P G a b ->
 lin3xx7_law.slotRead P mg (lin3xv4_read.frontL b) (fun T=>trailRuns [sixGap P] (lin3xt2_walk.leanRearG P x G K a b T)).
Proof.
 intros R0 R1 W. exists (lin3ya8_z_xv4_read.growL P a b). split;[unfold lin3ya8_z_xv4_read.growL;destruct a,b;lia|]. split;[unfold lin3ya8_z_xv4_read.growL;destruct a,b;lia|].
 intros y s Y Lim Fr. exact (read_leanF mg a b y s R0 R1 W Y ltac:(lia) Fr).
Qed.
End Read.
