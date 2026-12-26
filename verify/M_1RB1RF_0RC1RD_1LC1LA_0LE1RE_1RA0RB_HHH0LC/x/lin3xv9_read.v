(* lin3xv9_read (lin3xv9, 2026-12-25): THE NEXT PASS READS TWO TRAINS IN A ROW behind any markers.  Route free, over the shared base.
   Tape: markers gs (any number, the last one 2 mod 4), the train of size K with rest r0 (2 mod 4), the train of size n with rest fee.
   read_two: when markers + K + n = 2P + 2 the pass arrives on KV with THE GROWTH 2P + 7, the same for every split.
   Two tapes have this shape: a root contact that falls as a whole train after j drops (lin3xu2_row.leanBack) and the lean tape (lin3exi_walk.leanRear).
   Every marker needs only 4^(P/2) (lin3xv7_num.cost_half), not 4^(P-10) as in lin3exi_bottom.read_unit. *)
From L3 Require lin3k_phi lin3e111_int lin3e723_train lin3e723_intro lin3xs6_z_e734_frozen lin3e39_sz lin3xs6_z_v13_slot lin3xs6_z_v21_walk lin3xe3_bottom lin3xs6_z_xe3_bottom lin3exi_bottom lin3ya8_z_exi_bottom lin3xv7_num lin3xv7_read lin3x11_debris.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e17_val lin3e20_zone lin3e51_sweepv lin3e35_hcr lin3e105_skel lin3e111_marg lin3e123_tg lin3e525_tick lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e718_object lin3e93_sweep lin3f10_guard lin3xs6_z_f10_guard lin3f23_read lin3xs6_z_f23_read lin3f27_link lin3xs6_z_f27_link lin3h97_link lin3xs6_z_h97_link lin3i03_meter lin3i42_link lin3xs6_z_i42_link.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 BQ.
Local Notation endRes := lin3exi_bottom.endRes.
Local Notation markFit := lin3xv7_read.markFit.
Definition arrives mg P q s : Prop := stateG mg P (FE,3) q s \/ stateG mg P (FV,3) (S q) s.
Lemma six_fit P j : 512<=P -> S (P/2)<=S j -> j<=P -> markFit P (sixGap j).
Proof.
 intros L Lo Hi. unfold lin3xv7_read.markFit. rewrite lin3xe3_num.six_val. pose proof (pow4_L j) as E. rewrite <-p4_eq,p4S' in E.
 pose proof (lin3x11_debris.p4_mono (P/2) j ltac:(lia)) as A. pose proof (lin3x11_debris.p4_mono j (Pnx P) ltac:(unfold Pnx;lia)) as B.
 pose proof (big_price (P/2) ltac:(apply Nat.div_le_lower_bound;lia)) as C. lia.
Qed.
Section Read.
Variables (P K n:nat) (g0:N) (gs:list N) (r0 fee:N).
Hypothesis Big : 512<=P.
Hypothesis Fit : Forall (markFit P) (g0::gs).
Hypothesis Last : forall b,endRes b (g0::gs)=2.
Hypothesis Kb : 1<=K<=2*P.
Hypothesis Nb : P/2+1<=n<=P.
Hypothesis Sum : length (g0::gs)+K+n=2*P+2.
Hypothesis R0 : markFit P r0 /\ rN r0=2.
Hypothesis Fe : markFit P fee.
Theorem read_two mg q s : rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+4*P+13<=limit P -> arrives mg P q s ->
 exists o l e,StepM s o l e /\ margin (mg+1) (p4 (Pnx P)) KV 1 (q+2*P+7) (rN fee) e /\
  forall T,den (trailRuns (g0::gs) (runsA K (Some r0) (runsA n (Some fee) T))) 0inf=o (den T 0inf).
Proof.
 intros O0 O1 Q Lim H. set (C:=Pnx P) in *. cbn [length] in Sum.
 assert (R:(1<=mg+1)%Z) by (unfold rOK in O1;lia).
 assert (Q64:64<=q) by (unfold C,Pnx in Q;lia).
 assert (Mono:(p4 P<=p4 C)%Z) by (apply lin3x11_debris.p4_mono;unfold C,Pnx;lia). pose proof (lin3xv7_read.half_le P) as Hf.
 pose proof (big_price C ltac:(unfold C,Pnx;lia)) as X1.
 set (w:=p4 (P/2)) in *.
 assert (Cost:forall j,j<=4*P+13 -> (BQ (q+j)<=w)%Z) by (intros j J;apply lin3xv7_num.cost_half;[exact Big|lia]).
 pose proof (limit_mono P C ltac:(unfold C,Pnx;lia)) as LC.
 pose proof (Cost 0 ltac:(lia)) as C0. rewrite Nat.add_0_r in C0. pose proof (Cost 1 ltac:(lia)) as C1. rewrite Nat.add_1_r in C1.
 pose proof (Forall_inv Fit) as F0. pose proof (Forall_inv_tail Fit) as Fl. unfold lin3xv7_read.markFit in F0. fold C w in F0.
 assert (Mk:exists a,vmk s g0=Some a /\ margin (mg+1) (p4 C) KE 1 (S q) (rN g0) a).
 { destruct H as [H|H];unfold stateG in H;cbn [fst snd fK sH] in H.
   - pose proof (lift_any mg (p4 P) C KE 1 q 3 s O0 (p4_nonneg P) ltac:(unfold C,Pnx in Q|-*;lia) H) as H1.
     exact (lin3xs6_z_xe3_bottom.mark_any (mg+1) (p4 C) 1 q 3 s g0 R H1 ltac:(lia) ltac:(lia) Q64 ltac:(lia) ltac:(lia)).
   - pose proof (lift_any mg (p4 P) C KV 1 (S q) 3 s O0 (p4_nonneg P) ltac:(unfold C,Pnx in Q|-*;lia) H) as H1.
     exact (lin3xs6_z_v13_slot.rejoin_any (mg+1) (p4 C) 1 (S q) s g0 R ltac:(lia) ltac:(lia) ltac:(lia) H1 ltac:(lia) ltac:(lia)). }
 destruct Mk as (a & E0 & H0).
 destruct (lin3ya8_z_exi_bottom.marks (mg+1) (p4 C) 1 w gs R ltac:(lia) ltac:(lia)
   ltac:(eapply Forall_impl;[|exact Fl];intros m Hm;exact Hm) (S q) (rN g0) a ltac:(lia) ltac:(intros j J;replace (S q+j) with (q+S j) by lia;apply Cost;lia) H0) as (s1 & E1 & H1).
 pose proof (Last 0) as Lr. cbn [lin3exi_bottom.endRes] in Lr. rewrite Lr in H1.
 destruct (scale_six (mg+1) C KE 1 K R ltac:(unfold C,Pnx;lia) ltac:(discriminate) ltac:(unfold C,Pnx;lia) (S q+length gs) s1 ltac:(lia) ltac:(lia) H1) as (s2 & E2 & H2).
 set (a1:=S (length gs)+K) in *. replace (S q+length gs+K) with (q+a1) in H2 by (unfold a1;lia). pose proof (Cost a1 ltac:(unfold a1;lia)) as C2.
 destruct R0 as (Rf & Rr). unfold lin3xv7_read.markFit in Rf,Fe. fold C w in Rf,Fe.
 destruct (bank_end (mg+1) (p4 C) KE 1 (q+a1) s2 r0 KV 1 (3+(q+a1)) R ltac:(lia) ltac:(lia) ltac:(lia) ltac:(discriminate) H2 ltac:(lia) ltac:(lia) eq_refl) as (s3 & E3 & H3).
 rewrite Rr in H3. replace (3+(q+a1)) with (q+(a1+3)) in H3 by lia. pose proof (Cost (a1+3) ltac:(unfold a1;lia)) as C3.
 pose proof (six_fit P (n-1) Big ltac:(lia) ltac:(lia)) as S1. unfold lin3xv7_read.markFit in S1. fold C w in S1.
 destruct (lin3xs6_z_v21_walk.rejoin_two (mg+1) (p4 C) 1 (q+(a1+3)) s3 (sixGap (n-1)) R ltac:(lia) ltac:(lia) ltac:(lia) H3 ltac:(lia) ltac:(lia)) as (s4 & E4 & H4).
 unfold sixGap in H4. rewrite lin3e111_int.six_res in H4.
 destruct (scale_six (mg+1) C KE 1 (n-1) R ltac:(unfold C,Pnx;lia) ltac:(discriminate) ltac:(unfold C,Pnx;lia) (q+(a1+3)) s4 ltac:(lia) ltac:(unfold a1;lia) H4) as (s5 & E5 & H5).
 replace (q+(a1+3)+(n-1)) with (q+(2*P+4)) in H5 by (unfold a1;lia). pose proof (Cost (2*P+4) ltac:(lia)) as C5.
 destruct (bank_end (mg+1) (p4 C) KE 1 (q+(2*P+4)) s5 fee KV 1 (3+(q+(2*P+4))) R ltac:(lia) ltac:(lia) ltac:(lia) ltac:(discriminate) H5 ltac:(lia) ltac:(lia) eq_refl) as (s6 & E6 & H6).
 replace (3+(q+(2*P+4))) with (q+2*P+7) in H6 by lia.
 assert (Y1:vobj s (OA ((g0::gs)++dtsN K) r0)=Some s3) by (cbn [vobj app vtrain];rewrite E0,vtrain_app,E1,E2;exact E3).
 assert (Y2:vobj s3 (OA ([]++dtsN n) fee)=Some s6).
 { replace n with (S (n-1)) at 1 by lia. cbn [vobj app dtsN vtrain]. unfold sixGap in E4. rewrite E4,E5. exact E6. }
 do 2 eexists. exists s6. split;[exact (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ Y1) (fullM_motion _ _ _ _ Y2))|]. split;[exact H6|].
 intro T. pose proof (proj1 Kb) as K1.
 rewrite (view_unit (g0::gs) K r0 _ K1).
 change (runsA n (Some fee) T) with (trailRuns [] (runsA n (Some fee) T)). rewrite (view_unit [] n fee _ ltac:(lia)). reflexivity.
Qed.
End Read.
