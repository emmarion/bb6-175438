From L3 Require lin3ya8_z_xt2_prod lin3xs6_z_e714_reserve lin3xs6_z_f10_guard lin3xs6_z_e727_six lin3xs6_z_h97_link lin3xs6_z_v13_scan lin3xs6_z_i42_link lin3ya8_z_xu3_core lin3ya8_z_xu3_back lin3xu3_core.
From L3 Require lin3xt2_prod lin3xt2_site lin3xt2_read lin3xf1_root lin3x05_guard lin3x05_slot lin3x05_one lin3xe3_root lin3xu2_root lin3xu2_enter lin3xu9_visit lin3xu9_cast lin3xu9_res lin3xu3_back lin3xv7_num lin3xv7_read lin3v13_scan lin3v13_link lin3xs4_parts lin3w23_marker lin3e83_law lin3e727_six lin3i09_trail lin3h97_link lin3i03_meter lin3e716_iter lin3e720_land lin3e786_switch lin3e504_hist lin3e669_origin lin3e669_align lin3exk_root lin3exk_contact lin3xd0_row lin3xt9_core.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone lin3e35_kap lin3e41_tow lin3e221_loop lin3e223_place lin3e227_upper lin3e525_tick lin3e573_order lin3e659_bound lin3e671_law lin3e699_guard lin3e714_train.
From L3 Require Import lin3b1_jump lin3e35_hcr lin3e9_inv lin3e573_order lin3e668_law lin3e259_index lin3e257_measured lin3e227_upper lin3xv7_num.
From L3 Require Import lin3e774_residue lin3e775_walk lin3xu2_core lin3xu2_row lin3xu2_seed.
From L3 Require lin3xw4_num lin3xw4_visit lin3xv7_three lin3xv7_root lin3xv7_read lin3f23_bottom lin3e723_intro lin3e722_price lin3e271_full lin3e42_fast lin3e39_sz lin3h97_link.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
From L3 Require lin3xv9_read lin3xv9_deep lin3xv9_fall lin3e35_hcr lin3e111_int lin3exi_bottom lin3xe3_bottom lin3xe3_num lin3xs6_z_e734_frozen lin3e723_train lin3xu3_num lin3xu9_mark.
(* lin3xw4b_read (stage lin3xw4b): THE NEXT PASS READS A SLOT WHOSE REGISTER FELL AS A WHOLE TRAIN after P/2 drops (15 A > 512 X, lin3xv9_deep.deepFall).  Any row, no level, shared base.
   The reading itself is lin3xv9_read.read_two (two trains in a row); the numbers are lin3xv9_deep.deep_numbers.  New here: the slot's own fee and older word.
   train_slot : date 2 mod 4 (no older word): exit FV, residue 3, growth 2 P + 7;  date 0 mod 4 (older word): exit F1, growth 4 P + 11.  The exits are the other way round than on the strips (lin3xw4_read.read_slot). *)
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ tollL AP KR shortCost shortToken LpN.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation rN := lin3e105_skel.rN.
Local Notation RegSz := lin3e38_sz.RegSz.
Local Notation ChSz := lin3e39_sz.ChSz.
Local Notation markFit := lin3xv7_read.markFit.
Local Notation endRes := lin3exi_bottom.endRes.
Definition trainRead P (g:N) (b:option N) : Prop := markFit P g /\ match b with None => rN g=3 | Some gf => rN g=1 /\ lin3e723_intro.priceB P gf /\ lin3e723_intro.residueB P gf=3 end.
Definition frontT (b:option N) : lin3f27_link.front := match b with None => FV | Some _ => F1 end.
Definition growT P (b:option N) : nat := match b with None => 2*P+7 | Some _ => 4*P+11 end.
Section Train.
Variables (P h:nat) (x:Z).
Hypothesis Rg : RegSz P.
Hypothesis Ch : ChSz P.
Hypothesis M4 : (P mod 4=0)%nat.
Hypothesis H2 : (2<=h)%nat.
Hypothesis J : (h+P/2<P)%nat.
Hypothesis W : windowed P h x.
Hypothesis Sl : exists a b G,highSlot P x a b G.
Hypothesis Hi : (512*scale P<15*lin3e772_index.chargeAt P x)%Z.
Hypothesis X9 : (0<=x<=9*scale P)%Z.
Hypothesis Deep : lin3xv9_deep.deepFall P x.
Theorem fall_nums : let '(ws,(q,n,T,v)):=cascadeH P (P/2-1) x in
 length (sixLabel P::ws)=P/2 /\ P/2+1<=n<=P /\ q+n=P+P/2 /\ Forall (fun m=>scale (P/2)+2<=m<=64*(scale P*scale P))%Z (ws++[v]) /\
 (scale (P/2)<= -T-8*Z.of_N (LpN q)-6<=64*(scale P*scale P))%Z /\ ((-T-8*Z.of_N (LpN q)-6) mod 4=2)%Z /\ fellAll q T.
Proof. destruct Sl as (a & b & G & S0). exact (lin3xv9_deep.deep_numbers P h x a b G Rg M4 H2 J (lin3xu9_cast.fam_windowed P h x W) S0 Hi X9 Deep). Qed.
Theorem train_slot mg g b y s : lin3xs6_z_f10_guard.rOK mg -> lin3xs6_z_f10_guard.rOK (mg+1) -> trainRead P g b -> Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+4*P+13<=limit P -> lin3ya8_z_xu3_core.frontX 1 mg P y s ->
 exists o l e,lin3i03_meter.StepM s o l e /\ lin3xs6_z_i42_link.stateG (mg+1) (Pnx P) (frontT b,3) (y+growT P b) e /\
  forall R,den (leanBack P (P/2-1) x g (runsB P b R)) 0inf=o (den R 0inf).
Proof.
 intros R0 R1 (Fe & Rs) Y Lim Fr. pose proof fall_nums as Nm. pose proof (proj1 Rg) as Big. pose proof (lin3e38_sz.A_big P Rg) as Bg. change (4^Z.of_nat P)%Z with (scale P) in Bg.
 pose proof (Nat.div_mod_eq P 4) as D4. pose proof (Nat.div_mod_eq P 2) as D2. pose proof (Nat.mod_upper_bound P 2 ltac:(lia)) as B2.
 destruct (cascadeH P (P/2-1) x) as [ws [[[q n] T] v]] eqn:Ec. destruct Nm as (Len & N & Q & All & Rb & Rm & _).
 assert (Pn:(p4 (Pnx P)=65536*((scale P*scale P)*(scale P*scale P)))%Z) by apply lin3xu3_num.pnx_big.
 pose proof (scale_pos P) as X1. assert (Sq:(scale P<=scale P*scale P /\ scale P*scale P<=(scale P*scale P)*(scale P*scale P))%Z) by (split;nia).
 pose proof (lin3xu9_mark.scale_mono (P/2) P ltac:(lia)) as Hf. pose proof (scale_pos (P/2)) as H1.
 assert (Hs:p4 (P/2)=scale (P/2)) by apply lin3xv7_root.p4_scale.
 assert (Ld:Forall (markFit P) (dropped ((sixLabel P::ws)++[v]) (Z.of_nat (6*lin3k_phi.Lp q+2)))).
 { unfold dropped. apply Forall_app. split.
   - rewrite Forall_map. cbn [app]. constructor.
     + unfold lin3xv7_read.markFit,sixLabel. pose proof (lin3e17_law.LpN_Z P) as LP. fold (scale (S P)) in LP. rewrite scaleS in LP. lia.
     + eapply Forall_impl;[|exact All]. intros m Hm. cbv beta in Hm. unfold lin3xv7_read.markFit. lia.
   - constructor;[|constructor]. replace (Z.to_N (Z.of_nat (6*lin3k_phi.Lp q+2)-2)) with (lin3e525_tick.sixGap q) by (rewrite <-lin3xe3_bottom.six_as;lia). exact (lin3xv9_read.six_fit P q ltac:(lia) ltac:(lia) ltac:(lia)). }
 assert (Le:forall b0,endRes b0 (dropped ((sixLabel P::ws)++[v]) (Z.of_nat (6*lin3k_phi.Lp q+2)))=2).
 { intro b0. unfold dropped. rewrite lin3exi_bottom.endRes_snoc. replace (Z.to_N (Z.of_nat (6*lin3k_phi.Lp q+2)-2)) with (lin3e525_tick.sixGap q) by (rewrite <-lin3xe3_bottom.six_as;lia). exact (lin3e111_int.six_res q). }
 assert (Ln:length (dropped ((sixLabel P::ws)++[v]) (Z.of_nat (6*lin3k_phi.Lp q+2)))=P/2+2) by (unfold dropped;rewrite length_app,length_map,length_app;cbn [length] in *;lia).
 set (ds:=dropped ((sixLabel P::ws)++[v]) (Z.of_nat (6*lin3k_phi.Lp q+2))) in *. destruct ds as [|g0 gs] eqn:Ed;[cbn [length] in Ln;lia|].
 set (r0:=Z.to_N (-T-8*Z.of_N (LpN q)-6)).
 assert (Rf:markFit P r0).
 { unfold lin3xv7_read.markFit,r0. rewrite Hs,Pn. clear - Rb Sq H1 X1. lia. }
 assert (Rz:(0<= -T-8*Z.of_N (LpN q)-6)%Z) by (clear - Rb H1;lia).
 destruct (lin3xv9_read.read_two P q n g0 gs r0 g ltac:(lia) Ld Le ltac:(lia) ltac:(lia) ltac:(lia) (conj Rf (lin3xv9_fall.mod4_two _ Rz Rm)) Fe mg y s R0 R1 Y Lim Fr) as (o & l & e & Run & Mg & D).
 assert (Sh:forall X,leanBack P (P/2-1) x g X=trailRuns (g0::gs) (runsA q (Some r0) (runsA n (Some g) X))) by (intro X;unfold leanBack;rewrite Ec;fold ds;rewrite Ed;reflexivity).
 destruct b as [gf|].
 - destruct Rs as (Rm1 & Pb & Rb3). change (rN g) with (lin3e105_skel.rN g) in Mg. rewrite Rm1 in Mg.
   pose proof (lin3f27_link.limit_mono P (2*P+1) ltac:(lia)) as L2.
   assert (WE:lin3e723_train.wideEnough P (y+2*P+7)) by (unfold lin3e723_train.wideEnough;lia).
   destruct (lin3xs6_z_e734_frozen.variable_B (mg+1) P (y+2*P+7) e gf ltac:(unfold lin3xs6_z_f10_guard.rOK in R1;lia) Ch WE Pb Mg) as (f & Xo & F). rewrite Rb3 in F.
   do 2 eexists. exists f. split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ Run (lin3i03_meter.vobjXM_ok _ _ _ Xo))|]. split.
   + unfold lin3xs6_z_i42_link.stateG. cbn [fst snd frontT growT]. replace (y+(4*P+11)) with (y+2*P+7+lin3e20_zone.PEof P) by (unfold lin3e20_zone.PEof;lia). exact F.
   + intro X. rewrite Sh,D,lin3h97_link.frozen_view. reflexivity.
 - exists o,l,e. split;[exact Run|]. split;[|intro X;rewrite Sh;exact (D X)]. rewrite Rs in Mg. unfold growT. replace (y+(2*P+7)) with (y+2*P+7) by lia. exact Mg.
Qed.
End Train.
