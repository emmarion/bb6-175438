(* lin3xz3_train (stage lin3xz3), the text of lin3ya4_miss1 with the floor an argument (first_train, next_train, two_trains): TWO TRAINS READ AT EITHER HEAD DIGIT x, WITH THE FLOOR 4^f IN PLACE OF 4^(P/2),
   f any index with lin3xx3_fit.floorOK.  lin3ya4_miss1 is the case f = P/2; lin3xx3_read.read_two is the case x = 1.   No row, no route. *)
From L3 Require lin3ya4_miss1 lin3xx3_fit lin3xx3_read lin3e111_int lin3e723_train lin3e723_intro lin3xs6_z_e734_frozen lin3e39_sz lin3xs6_z_v13_slot lin3xs6_z_v21_walk lin3xs6_z_xe3_bottom lin3xs6_z_i24_pair lin3exi_bottom lin3ya8_z_exi_bottom lin3xv7_num lin3xv7_read lin3xv9_read lin3x11_debris lin3xu3_core lin3ya8_z_xu3_core lin3f79_base lin3e107_cfold.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e17_val lin3e20_zone lin3e51_sweepv lin3e35_hcr lin3e105_skel lin3e111_marg lin3e123_tg lin3e525_tick lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e718_object lin3e93_sweep lin3f10_guard lin3xs6_z_f10_guard lin3f23_read lin3xs6_z_f23_read lin3f27_link lin3xs6_z_f27_link lin3h97_link lin3xs6_z_h97_link lin3i03_meter lin3i42_link lin3xs6_z_i42_link.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 BQ.
Local Notation endRes := lin3exi_bottom.endRes.
Local Notation fitF := lin3xx3_fit.fitF.
Local Notation StepX := lin3xu3_core.StepX.
Local Notation frontX := lin3ya8_z_xu3_core.frontX.
Local Notation trainX := lin3ya4_miss1.trainX.
Section Read.
Variables (x P f:nat).
Hypothesis X01 : x<=1.
Hypothesis Fo : lin3xx3_fit.floorOK P f.
Theorem first_train K (g0:N) gs (r0:N) mg q s : Forall (fitF P f) (g0::gs) -> (forall b,endRes b (g0::gs)=2) -> 1<=K<=2*P -> length (g0::gs)+K<=4*P -> fitF P f r0 ->
 rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+4*P+13<=limit P -> frontX x mg P q s ->
 exists o l e,StepX x s o l e /\ margin (mg+1) (p4 (Pnx P)) KV x (q+(length (g0::gs)+K+3)) (rN r0) e /\
  forall T,den (trailRuns (g0::gs) (runsA K (Some r0) T)) 0inf=o (den T 0inf).
Proof.
 pose proof Fo as (Big & Fl1 & Fl2 & _). assert (Fl3:2*f<=P) by (pose proof (Nat.div_mod_eq P 2);lia). clear Fl2.
 intros Fit Last Kb Sum Rf O0 O1 Q Lim H. set (C:=Pnx P) in *. cbn [length] in Sum|-*.
 assert (R:(1<=mg+1)%Z) by (unfold rOK in O1;lia).
 assert (Q64:64<=q) by (unfold C,Pnx in Q;lia).
 assert (Mono:(p4 P<=p4 C)%Z) by (apply lin3x11_debris.p4_mono;unfold C,Pnx;lia). pose proof (lin3xx3_fit.floor_le P f Fo) as Hf.
 pose proof (big_price C ltac:(unfold C,Pnx;lia)) as X1.
 set (w:=p4 f) in *.
 assert (Cost:forall j,j<=4*P+13 -> (BQ (q+j)<=w)%Z) by (intros j J;apply (lin3xx3_fit.cost_f P f);[exact Fo|lia]).
 pose proof (limit_mono P C ltac:(unfold C,Pnx;lia)) as LC.
 pose proof (Cost 0 ltac:(lia)) as C0. rewrite Nat.add_0_r in C0. pose proof (Cost 1 ltac:(lia)) as C1. rewrite Nat.add_1_r in C1.
 pose proof (Forall_inv Fit) as F0. pose proof (Forall_inv_tail Fit) as Fl. unfold lin3xx3_fit.fitF in F0,Rf. fold C w in F0,Rf.
 assert (Mk:exists a,vmk s g0=Some a /\ margin (mg+1) (p4 C) KE x (S q) (rN g0) a).
 { destruct H as [H|H].
   - pose proof (lift_any mg (p4 P) C KE x q 3 s O0 (p4_nonneg P) ltac:(unfold C,Pnx in Q|-*;lia) H) as H1.
     exact (lin3xs6_z_xe3_bottom.mark_any (mg+1) (p4 C) x q 3 s g0 R H1 ltac:(lia) ltac:(lia) Q64 ltac:(lia) ltac:(lia)).
   - pose proof (lift_any mg (p4 P) C KV x (S q) 3 s O0 (p4_nonneg P) ltac:(unfold C,Pnx in Q|-*;lia) H) as H1.
     exact (lin3xs6_z_v13_slot.rejoin_any (mg+1) (p4 C) x (S q) s g0 R ltac:(lia) ltac:(lia) ltac:(lia) H1 ltac:(lia) ltac:(lia)). }
 destruct Mk as (a & E0 & H0).
 destruct (lin3ya8_z_exi_bottom.marks (mg+1) (p4 C) x w gs R ltac:(lia) ltac:(lia)
   ltac:(eapply Forall_impl;[|exact Fl];intros m Hm;exact Hm) (S q) (rN g0) a ltac:(lia) ltac:(intros j J;replace (S q+j) with (q+S j) by lia;apply Cost;lia) H0) as (s1 & E1 & H1).
 pose proof (Last 0) as Lr. cbn [lin3exi_bottom.endRes] in Lr. rewrite Lr in H1.
 destruct (scale_six (mg+1) C KE x K R ltac:(unfold C,Pnx;lia) ltac:(discriminate) ltac:(unfold C,Pnx;lia) (S q+length gs) s1 ltac:(lia) ltac:(lia) H1) as (s2 & E2 & H2).
 set (a1:=S (length gs)+K) in *. replace (S q+length gs+K) with (q+a1) in H2 by (unfold a1;lia). pose proof (Cost a1 ltac:(unfold a1;lia)) as C2.
 destruct (bank_end (mg+1) (p4 C) KE x (q+a1) s2 r0 KV x (3+(q+a1)) R ltac:(lia) ltac:(lia) ltac:(lia) ltac:(discriminate) H2 ltac:(lia) ltac:(lia) eq_refl) as (s3 & E3 & H3).
 replace (3+(q+a1)) with (q+(a1+3)) in H3 by lia.
 assert (Y1:vobj s (OA ((g0::gs)++dtsN K) r0)=Some s3) by (cbn [vobj app vtrain];rewrite E0,vtrain_app,E1,E2;exact E3).
 do 2 eexists. exists s3. split;[exact (trainX x _ _ _ _ Y1)|]. split;[exact H3|].
 intro T. rewrite (view_unit (g0::gs) K r0 _ (proj1 Kb)). reflexivity.
Qed.
Theorem next_train n (fee:N) mg q s : f+1<=n<=P -> fitF P f fee -> rOK mg -> 64<=q -> q+(2*P+12)<=limit P -> margin mg (p4 (Pnx P)) KV x q 2 s ->
 exists o l e,StepX x s o l e /\ margin mg (p4 (Pnx P)) KV x (q+n+2) (rN fee) e /\ forall T,den (runsA n (Some fee) T) 0inf=o (den T 0inf).
Proof.
 pose proof Fo as (Big & Fl1 & Fl2 & _). assert (Fl3:2*f<=P) by (pose proof (Nat.div_mod_eq P 2);lia). clear Fl2.
 intros Nb Fe O1 Q Lim H3. set (C:=Pnx P) in *. assert (R:(1<=mg)%Z) by (unfold rOK in O1;lia).
 assert (Mono:(p4 P<=p4 C)%Z) by (apply lin3x11_debris.p4_mono;unfold C,Pnx;lia). pose proof (lin3xx3_fit.floor_le P f Fo) as Hf.
 pose proof (big_price C ltac:(unfold C,Pnx;lia)) as X1. set (w:=p4 f) in *.
 assert (Cost:forall j,j<=2*P+12 -> (BQ (q+j)<=w)%Z) by (intros j J;apply (lin3xx3_fit.cost_f P f);[exact Fo|lia]).
 pose proof (limit_mono P C ltac:(unfold C,Pnx;lia)) as LC. unfold lin3xx3_fit.fitF in Fe. fold C w in Fe.
 pose proof (Cost 0 ltac:(lia)) as C0. rewrite Nat.add_0_r in C0.
 pose proof (lin3xx3_read.six_fit P f (n-1) Fo ltac:(lia) ltac:(lia)) as S1. unfold lin3xx3_fit.fitF in S1. fold C w in S1.
 destruct (lin3xs6_z_v21_walk.rejoin_two mg (p4 C) x q s (sixGap (n-1)) R ltac:(lia) ltac:(lia) ltac:(lia) H3 ltac:(lia) ltac:(lia)) as (s4 & E4 & H4).
 unfold sixGap in H4. rewrite lin3e111_int.six_res in H4.
 destruct (scale_six mg C KE x (n-1) R ltac:(unfold C,Pnx;lia) ltac:(discriminate) ltac:(unfold C,Pnx;lia) q s4 ltac:(lia) ltac:(lia) H4) as (s5 & E5 & H5).
 pose proof (Cost (n-1) ltac:(lia)) as C5.
 destruct (bank_end mg (p4 C) KE x (q+(n-1)) s5 fee KV x (3+(q+(n-1))) R ltac:(lia) ltac:(lia) ltac:(lia) ltac:(discriminate) H5 ltac:(lia) ltac:(lia) eq_refl) as (s6 & E6 & H6).
 replace (3+(q+(n-1))) with (q+n+2) in H6 by lia.
 assert (Y2:vobj s (OA ([]++dtsN n) fee)=Some s6).
 { replace n with (S (n-1)) at 1 by lia. cbn [vobj app dtsN vtrain]. unfold sixGap in E4. rewrite E4,E5. exact E6. }
 do 2 eexists. exists s6. split;[exact (trainX x _ _ _ _ Y2)|]. split;[exact H6|].
 intro T. change (runsA n (Some fee) T) with (trailRuns [] (runsA n (Some fee) T)). rewrite (view_unit [] n fee _ ltac:(lia)). reflexivity.
Qed.
Theorem two_trains K n (g0:N) gs (r0 fee:N) mg q s : Forall (fitF P f) (g0::gs) -> (forall b,endRes b (g0::gs)=2) -> 1<=K<=2*P -> f+1<=n<=P -> length (g0::gs)+K+n=2*P+2 ->
 fitF P f r0 -> rN r0=2 -> fitF P f fee -> rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+4*P+13<=limit P -> frontX x mg P q s ->
 exists o l e,StepX x s o l e /\ margin (mg+1) (p4 (Pnx P)) KV x (q+2*P+7) (rN fee) e /\
  forall T,den (trailRuns (g0::gs) (runsA K (Some r0) (runsA n (Some fee) T))) 0inf=o (den T 0inf).
Proof.
 pose proof Fo as (Big & Fl1 & Fl2 & _). assert (Fl3:2*f<=P) by (pose proof (Nat.div_mod_eq P 2);lia). clear Fl2.
 intros Fit Last Kb Nb Sum Rf Rr Fe O0 O1 Q Lim H.
 destruct (first_train K g0 gs r0 mg q s Fit Last Kb ltac:(lia) Rf O0 O1 Q Lim H) as (o1 & l1 & s1 & S1 & M1 & D1). rewrite Rr in M1.
 destruct (next_train n fee (mg+1) (q+(length (g0::gs)+K+3)) s1 Nb Fe O1 ltac:(unfold Pnx in Q;lia) ltac:(lia) M1) as (o2 & l2 & s2 & S2 & M2 & D2).
 do 2 eexists. exists s2. split;[exact (lin3xu3_core.StepX_trans _ _ _ _ _ _ _ _ S1 S2)|].
 split;[replace (q+2*P+7) with (q+(length (g0::gs)+K+3)+n+2) by lia;exact M2|]. intro T. rewrite D1,D2. reflexivity.
Qed.
End Read.
