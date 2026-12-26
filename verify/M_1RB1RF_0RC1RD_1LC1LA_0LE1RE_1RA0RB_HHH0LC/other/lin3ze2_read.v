(* lin3ze2_read (stage lin3ze2; proofs of lin3xz1_read1 and lin3xz1_band.Train with the other head digit): THE CHILD'S REGISTER (step StepOKL) READS THE SLOTS OF AN UNPAID ROW FROM ITS FRONT F1 (K1, HEAD 1).
   first_train1 : markers and a train, K1 head 1 -> KE head 0;   fee_train0 : the fee's train, KE head 0 -> KV head 0;   two_trains1 : both;
   lean_one     : the lean rear with any floor f (exit lin3xz1_read1.front1);   lean_zeroX : the same from KE or KV, head 0 (lin3ya8_z_xu3_core.frontX 0).
   The FE side (KE head 0) is in lin3ya4_lean0, lin3xz3_high, lin3xz3_band, lin3xx7_read, lin3ya4_high1.   Every size P; no row, no route, no level, no test. *)
From L3 Require lin3ya8_z_xu3_core lin3xz3_train lin3e227_upper lin3f27_link lin3xz1_read1 lin3xs6_z_v23_word lin3ya4_lean0 lin3xx3_fit lin3xx3_read lin3xv7_num lin3xv7_read lin3x11_debris lin3ya4_miss1 lin3xt2_walk lin3xt2_read lin3exi_bottom lin3ya8_z_xv4_read lin3xv4_read lin3f23_bottom lin3f79_base lin3xs6_z_f27_link.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3b1_jump lin3e17_val lin3e20_zone lin3e51_sweepv lin3e35_hcr lin3e105_skel lin3e111_marg lin3e123_tg lin3e525_tick lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e718_object lin3e93_sweep lin3f10_guard lin3xs6_z_f10_guard lin3f23_read lin3xs6_z_f23_read lin3f27_link lin3h97_link lin3xs6_z_h97_link.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 BQ.
Local Notation endRes := lin3exi_bottom.endRes.
Local Notation fitF := lin3xx3_fit.fitF.
Local Notation StepOKL := lin3f79_base.StepOKL.
Local Notation transL := lin3f79_base.StepOKL_trans.
Local Notation itemL := lin3f79_base.vitemVC_okL.
Local Notation fullL := lin3f79_base.full_motionL.
Lemma marks_h r X V h gs : (1<=r)%Z -> (64<=X)%Z -> (V<=X)%Z -> Forall (fun g=>(V<=Z.of_N g<=64*X)%Z) gs ->
 forall q b s,64<=q -> (forall j,j<=length gs -> (BQ (q+j)<=V)%Z) -> margin r X K1 h q b s ->
 exists d,vtrain s gs=Some d /\ margin r X K1 h (q+length gs) (endRes b gs) d.
Proof.
 intros R Y VX F. induction F as [|g gs Hg F IH];intros q b s Q Co M.
 - exists s. split;[reflexivity|]. cbn [length lin3exi_bottom.endRes]. rewrite Nat.add_0_r. exact M.
 - pose proof (Co 0 ltac:(lia)) as C0. rewrite Nat.add_0_r in C0.
   assert (Z0:(mkGc K1 b q<=Z.of_N g)%Z) by (pose proof (BQ_ge q);unfold mkGc;destruct b as [|[|[|[|[|b]]]]];lia).
   destruct (bank_marker r X K1 h q b s g R ltac:(lia) Y Q ltac:(discriminate) M Z0 ltac:(lia)) as (d & E & D).
   destruct (IH (S q) (rN g) d ltac:(lia) ltac:(intros j J;replace (S q+j) with (q+S j) by lia;apply Co;cbn [length];lia) D) as (e & E1 & D1).
   exists e. cbn [vtrain length lin3exi_bottom.endRes]. rewrite E. split;[exact E1|]. replace (q+S (length gs)) with (S q+length gs) by lia. exact D1.
Qed.
Section Train.
Variables (P f:nat).
Hypothesis Fo : lin3xx3_fit.floorOK P f.
Theorem first_train1 K (g0:N) gs (r0:N) mg q s : Forall (fitF P f) (g0::gs) -> (forall b,endRes b (g0::gs)=2) -> 1<=K<=2*P -> length (g0::gs)+K<=4*P -> fitF P f r0 ->
 rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+4*P+13<=limit P -> margin mg (p4 P) K1 1 q 3 s ->
 exists o l e,StepOKL s o l e /\ margin (mg+1) (p4 (Pnx P)) KE 0 (q+(length (g0::gs)+K+3)) (rN r0) e /\
  forall T,den (trailRuns (g0::gs) (runsA K (Some r0) T)) 0inf=o (den T 0inf).
Proof.
 pose proof Fo as (Big & Fl1 & Fl2 & _). assert (Fl3:2*f<=P) by (pose proof (Nat.div_mod_eq P 2);lia). clear Fl2.
 intros Fit Last Kb Sum Rf O0 O1 Q Lim H. set (C:=Pnx P) in *. cbn [length] in Sum|-*. assert (R:(1<=mg+1)%Z) by (unfold rOK in O1;lia).
 assert (Mono:(p4 P<=p4 C)%Z) by (apply lin3x11_debris.p4_mono;unfold C,Pnx;lia). pose proof (lin3xx3_fit.floor_le P f Fo) as Hf. pose proof (lin3e714_train.big_price C ltac:(unfold C,Pnx;lia)) as X1.
 assert (Cost:forall j,j<=4*P+13 -> (BQ (q+j)<=p4 f)%Z) by (intros j J;apply (lin3xx3_fit.cost_f P f);[exact Fo|lia]).
 pose proof (lin3f27_link.limit_mono P C ltac:(unfold C,Pnx;lia)) as LC. assert (Q64:64<=q) by (unfold C,Pnx in Q;lia).
 inversion_clear Fit as [|? ? F0 Fg]. unfold lin3xx3_fit.fitF in F0,Rf. fold C in F0,Rf.
 pose proof (Cost 0 ltac:(lia)) as C0. rewrite Nat.add_0_r in C0. pose proof (BQ_ge q) as B0.
 assert (Mk:exists a,vmk s g0=Some a /\ margin (mg+1) (p4 C) K1 1 (S q) (rN g0) a).
 { pose proof (lift_any mg (p4 P) C K1 1 q 3 s O0 (p4_nonneg P) ltac:(unfold C,Pnx in Q|-*;lia) H) as H1.
   exact (bank_marker (mg+1) (p4 C) K1 1 q 3 s g0 R ltac:(lia) X1 Q64 ltac:(discriminate) H1 ltac:(cbn [mkGc];lia) ltac:(lia)). }
 destruct Mk as (a & E0 & H0).
 destruct (marks_h (mg+1) (p4 C) (p4 f) 1 gs R X1 ltac:(lia) ltac:(eapply Forall_impl;[|exact Fg];intros z Hz;exact Hz) (S q) (rN g0) a ltac:(lia)
   ltac:(intros j J;replace (S q+j) with (q+S j) by lia;apply Cost;lia) H0) as (s1 & E1 & H1).
 pose proof (Last 0) as Lr. cbn [lin3exi_bottom.endRes] in Lr. rewrite Lr in H1.
 destruct (scale_six (mg+1) C K1 1 K R ltac:(unfold C,Pnx;lia) ltac:(discriminate) ltac:(unfold C,Pnx;lia) (S q+length gs) s1 ltac:(lia) ltac:(lia) H1) as (s2 & E2 & H2).
 set (b:=S (length gs)+K) in *. replace (S q+length gs+K) with (q+b) in H2 by (unfold b;lia). pose proof (Cost b ltac:(unfold b;lia)) as C2.
 destruct (bank_end (mg+1) (p4 C) K1 1 (q+b) s2 r0 KE 0 (3+(q+b)) R ltac:(lia) X1 ltac:(lia) ltac:(discriminate) H2 ltac:(lia) ltac:(lia) eq_refl) as (s3 & E3 & H3).
 replace (3+(q+b)) with (q+(b+3)) in H3 by lia.
 assert (Y1:vobj s (OA ((g0::gs)++dtsN K) r0)=Some s3) by (cbn [vobj app vtrain];rewrite E0,vtrain_app,E1,E2;exact E3).
 do 2 eexists. exists s3. split;[exact (fullL _ _ _ _ Y1)|]. split;[exact H3|].
 intro T. rewrite (view_unit (g0::gs) K r0 _ ltac:(lia)). reflexivity.
Qed.
(* the fee's train behind a register on KE, head 0 *)
Theorem fee_train0 n (fee:N) mg q s : f+1<=n<=P -> fitF P f fee -> rOK mg -> 64<=q -> q+(2*P+12)<=limit P -> margin mg (p4 (Pnx P)) KE 0 q 2 s ->
 exists o l e,StepOKL s o l e /\ margin mg (p4 (Pnx P)) KV 0 (q+n+3) (rN fee) e /\ forall T,den (runsA n (Some fee) T) 0inf=o (den T 0inf).
Proof.
 pose proof Fo as (Big & Fl1 & Fl2 & _). assert (Fl3:2*f<=P) by (pose proof (Nat.div_mod_eq P 2);lia). clear Fl2.
 intros Nb Fe O1 Q Lim H3. set (C:=Pnx P) in *. assert (R:(1<=mg)%Z) by (unfold rOK in O1;lia).
 assert (Mono:(p4 P<=p4 C)%Z) by (apply lin3x11_debris.p4_mono;unfold C,Pnx;lia). pose proof (lin3xx3_fit.floor_le P f Fo) as Hf.
 pose proof (lin3e714_train.big_price C ltac:(unfold C,Pnx;lia)) as X1.
 assert (Cost:forall j,j<=2*P+12 -> (BQ (q+j)<=p4 f)%Z) by (intros j J;apply (lin3xx3_fit.cost_f P f);[exact Fo|lia]).
 pose proof (lin3f27_link.limit_mono P C ltac:(unfold C,Pnx;lia)) as LC. unfold lin3xx3_fit.fitF in Fe. fold C in Fe.
 pose proof (Cost n ltac:(lia)) as C5.
 destruct (scale_six mg C KE 0 n R ltac:(unfold C,Pnx;lia) ltac:(discriminate) ltac:(unfold C,Pnx;lia) q s ltac:(lia) ltac:(lia) H3) as (s4 & E4 & H4).
 destruct (bank_end mg (p4 C) KE 0 (q+n) s4 fee KV 0 (3+(q+n)) R ltac:(lia) X1 ltac:(lia) ltac:(discriminate) H4 ltac:(lia) ltac:(lia) eq_refl) as (s5 & E5 & H5).
 replace (3+(q+n)) with (q+n+3) in H5 by lia.
 assert (Y2:vobj s (OA ([]++dtsN n) fee)=Some s5) by (cbn [vobj app];rewrite E4;exact E5).
 do 2 eexists. exists s5. split;[exact (fullL _ _ _ _ Y2)|]. split;[exact H5|].
 intro T. change (runsA n (Some fee) T) with (trailRuns [] (runsA n (Some fee) T)). rewrite (view_unit [] n fee _ ltac:(lia)). reflexivity.
Qed.
Theorem two_trains1 K n (g0:N) gs (r0 fee:N) mg q s : Forall (fitF P f) (g0::gs) -> (forall b,endRes b (g0::gs)=2) -> 1<=K<=2*P -> f+1<=n<=P -> length (g0::gs)+K+n=2*P+2 ->
 fitF P f r0 -> rN r0=2 -> fitF P f fee -> rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+4*P+13<=limit P -> margin mg (p4 P) K1 1 q 3 s ->
 exists o l e,StepOKL s o l e /\ margin (mg+1) (p4 (Pnx P)) KV 0 (q+2*P+8) (rN fee) e /\
  forall T,den (trailRuns (g0::gs) (runsA K (Some r0) (runsA n (Some fee) T))) 0inf=o (den T 0inf).
Proof.
 pose proof Fo as (Big & Fl1 & _). intros Fit Last Kb Nb Sum Rf Rr Fe O0 O1 Q Lim H.
 destruct (first_train1 K g0 gs r0 mg q s Fit Last Kb ltac:(lia) Rf O0 O1 Q Lim H) as (o1 & l1 & s1 & S1 & M1 & D1). rewrite Rr in M1.
 destruct (fee_train0 n fee (mg+1) (q+(length (g0::gs)+K+3)) s1 Nb Fe O1 ltac:(unfold Pnx in Q;lia) ltac:(lia) M1) as (o2 & l2 & s2 & S2 & M2 & D2).
 do 2 eexists. exists s2. split;[exact (transL _ _ _ _ _ _ _ S1 S2)|]. split;[replace (q+2*P+8) with (q+(length (g0::gs)+K+3)+n+3) by lia;exact M2|]. intro T. rewrite D1,D2. reflexivity.
Qed.
(* the older word behind KE, head 0 *)
Lemma word_end0 mg b r q s : 128<=P -> P mod 4=0 -> rOK (mg+1) -> lin3ya8_z_xv4_read.wordAt P r b -> Z.to_nat (mg+1-536870912)+(Pnx P+36)<=q -> q+2*P+8<=limit P -> margin (mg+1) (p4 (Pnx P)) KE 0 q r s ->
 exists o l e y,StepOKL s o l e /\ lin3xs6_z_f27_link.frontAt (mg+1) (Pnx P) (match b with None => lin3f27_link.FE | Some _ => lin3f27_link.F1 end) y e /\ q<=y<=q+2*P+5 /\ forall T,den (runsB P b T) 0inf=o (den T 0inf).
Proof.
 intros L D4 R1 W Lq Lim M. destruct b as [sv|];cbn [lin3ya8_z_xv4_read.wordAt] in *.
 - destruct W as (-> & Pb & Ch & Rb). destruct (lin3xs6_z_v23_word.word_from_E0 (mg+1) P sv q s R1 L D4 Pb Ch Rb Lq Lim M) as (e & X & F).
   do 2 eexists. exists e,(q+2*P+5). split;[exact (itemL _ _ _ X)|]. split;[exact F|]. split;[lia|]. intro T. rewrite lin3f23_bottom.frozen_rear. reflexivity.
 - subst r. do 2 eexists. exists s,q. split;[exact (lin3f79_base.vtrainC_okL [] s s eq_refl)|]. split;[exact M|]. split;[lia|reflexivity].
Qed.
(* THE LEAN REAR FROM F1; its marks and its rest are premises (two bands give them) *)
Theorem lean_one K x G mg a b q s : let g:=Z.to_N (Z.of_N G-4*(lin3e227_upper.tollL P-x)-12) in 976<=P -> P mod 4=0 -> 1<=K<P -> Forall (fitF P f) (sixGap P::lin3xt2_read.tailGs P K x) -> length (lin3xt2_read.tailGs P K x)=P-K+1 -> (forall b0,endRes b0 (lin3xt2_read.tailGs P K x)=2) ->
 fitF P f g -> rN g=rN G -> rOK mg -> rOK (mg+1) -> lin3ya8_z_xv4_read.slotRead P G a b -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+4*P+13<=limit P -> margin mg (p4 P) K1 1 q 3 s ->
 exists o l e y,StepOKL s o l e /\ lin3xs6_z_f27_link.frontAt (mg+1) (Pnx P) (lin3xz1_read1.front1 a b) y e /\ q<=y<=q+4*P+13 /\
  forall T,den (trailRuns [sixGap P] (lin3xt2_walk.leanRearG P x G K a b T)) 0inf=o (den T 0inf).
Proof.
 intros g Big D4 KP Fl Ll Lr Rf Rr R0 R1 W Q Lim H. pose proof Fo as (_ & Fl1 & Fl2 & _). assert (F2:2*f<=P) by (pose proof (Nat.div_mod_eq P 2);lia). clear Fl2.
 assert (Hh:(p4 f<=p4 P)%Z) by (apply lin3x11_debris.p4_mono;lia).
 destruct (first_train1 K _ _ g mg q s Fl ltac:(intro b0;cbn [lin3exi_bottom.endRes];apply Lr) ltac:(lia) ltac:(cbn [length];rewrite Ll;lia) Rf R0 R1 Q Lim H) as (o & l & e & Run & Mg & D).
 cbn [length] in Mg. rewrite Ll,Rr in Mg. replace (q+(S (P-K+1)+K+3)) with (q+P+5) in Mg by lia.
 assert (Sh:forall T,trailRuns [sixGap P] (lin3xt2_walk.leanRearG P x G K a b T)=trailRuns (sixGap P::lin3xt2_read.tailGs P K x) (runsA K (Some g) (runsA P a (runsB P b T)))) by reflexivity.
 destruct a as [y|];cbn [lin3ya8_z_xv4_read.slotRead] in W.
 - destruct W as (Rg & Yr & Wb). rewrite Rg in Mg.
   destruct (fee_train0 P y (mg+1) (q+P+5) e ltac:(lia) ltac:(unfold lin3xx3_fit.fitF;lia) R1 ltac:(lia) ltac:(lia) Mg) as (o2 & l2 & e2 & Run2 & M2 & D2).
   destruct (lin3ya4_lean0.word_zero P K G Big KP mg b (rN y) (q+P+5+P+3) e2 R1 Wb ltac:(lia) ltac:(lia) M2) as (o3 & l3 & e3 & y3 & Run3 & M3 & W3 & D3).
   do 2 eexists. exists e3,y3. split;[exact (transL _ _ _ _ _ _ _ Run (transL _ _ _ _ _ _ _ Run2 Run3))|]. split;[destruct b;exact M3|]. split;[lia|].
   intro T. rewrite Sh,D,D2,D3. reflexivity.
 - destruct (word_end0 mg b (rN G) (q+P+5) e ltac:(lia) D4 R1 W ltac:(lia) ltac:(lia) Mg) as (o3 & l3 & e3 & y3 & Run3 & M3 & W3 & D3).
   do 2 eexists. exists e3,y3. split;[exact (transL _ _ _ _ _ _ _ Run Run3)|]. split;[destruct b;exact M3|]. split;[lia|].
   intro T. rewrite Sh,D. cbn [runsA]. rewrite D3. reflexivity.
Qed.
(* THE LEAN REAR FROM KE / KV, HEAD 0, any floor (lin3xz3_high.slot_zeroF and lin3ya4_lean0.lean_slot with the marks as premises and both arrivals) *)
Theorem lean_zeroX K x G mg a b q s : let g:=Z.to_N (Z.of_N G-4*(lin3e227_upper.tollL P-x)-12) in 976<=P -> 1<=K<P -> Forall (fitF P f) (sixGap P::lin3xt2_read.tailGs P K x) -> length (lin3xt2_read.tailGs P K x)=P-K+1 -> (forall b0,endRes b0 (lin3xt2_read.tailGs P K x)=2) ->
 fitF P f g -> rN g=rN G -> rOK mg -> rOK (mg+1) -> lin3ya8_z_xv4_read.slotRead P G a b -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+4*P+13<=limit P -> lin3ya8_z_xu3_core.frontX 0 mg P q s ->
 exists o l e y,StepOKL s o l e /\ lin3xs6_z_f27_link.frontAt (mg+1) (Pnx P) (lin3xv4_read.frontL b) y e /\ q<=y<=q+4*P+13 /\
  forall T,den (trailRuns [sixGap P] (lin3xt2_walk.leanRearG P x G K a b T)) 0inf=o (den T 0inf).
Proof.
 intros g Big KP Fl Ll Lr Rf Rr R0 R1 W Q Lim H. pose proof Fo as (_ & Fl1 & Fl2 & _). assert (F2:2*f<=P) by (pose proof (Nat.div_mod_eq P 2);lia). clear Fl2.
 assert (Hh:(p4 f<=p4 P)%Z) by (apply lin3x11_debris.p4_mono;lia).
 destruct (lin3xz3_train.first_train 0 P f ltac:(lia) Fo K _ _ g mg q s Fl ltac:(intro b0;cbn [lin3exi_bottom.endRes];apply Lr) ltac:(lia) ltac:(cbn [length];rewrite Ll;lia) Rf R0 R1 Q ltac:(lia) H) as (o & l & e & Run & Mg & D).
 cbn [length] in Mg. rewrite Ll,Rr in Mg. replace (q+(S (P-K+1)+K+3)) with (q+P+5) in Mg by lia.
 assert (Sh:forall T,trailRuns [sixGap P] (lin3xt2_walk.leanRearG P x G K a b T)=trailRuns (sixGap P::lin3xt2_read.tailGs P K x) (runsA K (Some g) (runsA P a (runsB P b T)))) by reflexivity.
 destruct a as [y|];cbn [lin3ya8_z_xv4_read.slotRead] in W.
 - destruct W as (Rg & Yr & Wb). rewrite Rg in Mg.
   destruct (lin3xz3_train.next_train 0 P f ltac:(lia) Fo P y (mg+1) (q+P+5) e ltac:(lia) ltac:(unfold lin3xx3_fit.fitF;lia) R1 ltac:(lia) ltac:(lia) Mg) as (o2 & l2 & e2 & Run2 & M2 & D2).
   destruct (lin3ya4_lean0.word_zero P K G Big KP mg b (rN y) (q+P+5+P+2) e2 R1 Wb ltac:(lia) ltac:(lia) M2) as (o3 & l3 & e3 & y3 & Run3 & M3 & W3 & D3).
   do 2 eexists. exists e3,y3. split;[exact (transL _ _ _ _ _ _ _ Run (transL _ _ _ _ _ _ _ Run2 Run3))|]. split;[exact M3|]. split;[lia|].
   intro T. rewrite Sh,D,D2,D3. reflexivity.
 - destruct (lin3ya4_lean0.word_zero P K G Big KP mg b (rN G) (q+P+5) e R1 W ltac:(lia) ltac:(lia) Mg) as (o3 & l3 & e3 & y3 & Run3 & M3 & W3 & D3).
   do 2 eexists. exists e3,y3. split;[exact (transL _ _ _ _ _ _ _ Run Run3)|]. split;[exact M3|]. split;[lia|].
   intro T. rewrite Sh,D. cbn [runsA]. rewrite D3. reflexivity.
Qed.
End Train.
