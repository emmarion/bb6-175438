(* 2 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import b2_to_e25_far2 d44_to_e24_end_p1 e103_to_xv8_ftr e105_to_e107_skel e110_to_h08_path e111_to_e612_bound e12_to_e17_bval
 e17_to_f74_low e184_to_e227_upper e202_to_i05_turn e20_to_ex5_tie e229_to_e302_slope e232_to_e493_land e239_to_e506_start e246_to_i25_sizes
 e259_to_i38_budget e26_to_e485_digits e27_to_xv8_fall e30_to_e40_chk e38_to_e772_index e39_to_e365_tight e39_to_w08_pow e445_to_i49_final
 e448_to_f23_slots e499_to_e512_hit e650_to_xv4_visit e674_to_i47_put e678_to_e716_rear e679_to_e695_base e714_to_x04_gap e724_to_f80_f23_bottom
 e734_to_x03_tape e735_to_xv5_poly e736_to_x05_slot e741_to_v11_wordall e766_to_xt2_walk e774_to_xf2_cut e775_to_xu2_fall e83_to_e89_tokj
 e84_to_e714_step ex7_to_xu3_back exi_to_exk_root exk_to_xt9_core exv_to_xy0_read f17_to_h93_rows i03_to_zf0_contact i04_to_x47_face i24_to_x05_three
 v07_to_xb8_zeron w22_to_xh1_guard x11_to_xx1_num xd0_to_zg_restnum xf1_to_xz3_deep xi2_to_xt2_prod xs7_to_xw4_visit xv7_to_ya4_miss1 xv9_to_xx3_high
 xx3_to_xz3_train.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.

Module lin3xv9_fall.
(* An odd root above the ladder, past 512 X, where the register falls as a whole train of its own size: the front afterwards (exitF), the growth (growF)
   and the lean rear (leanB), for C = 1 and C = 3 mod 4. *)
Import lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone lin3e35_kap lin3e41_tow lin3e221_loop lin3e223_place lin3e525_tick lin3e659_bound lin3e671_law
 lin3e699_guard lin3e714_train lin3b1_jump lin3e35_hcr lin3e9_inv lin3e573_order lin3e668_law lin3e259_index lin3e257_measured lin3e227_upper
 lin3xv7_num lin3e774_residue lin3e775_walk lin3xu2_core lin3xu2_row lin3xu2_seed.
Local Open Scope list_scope. Local Open Scope nat_scope.
Local Notation contact := lin3x05_guard.contact.
Local Notation slots := lin3e720_land.slots.
Local Opaque rootDate lastTurn valueAt wideMarker lin3e93_sweep.p4 lin3e111_marg.BQ lin3e720_land.slots tollL AP KR lin3e786_switch.secondOut
 lin3e735_fee.middleFee lin3e288_reserve.save shortCost shortToken LpN lin3h15_e504_hist.due.
Local Notation low k := (lin3e257_measured.lowD k 3).
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation rN := lin3e105_skel.rN.
Local Notation sixGap := lin3e525_tick.sixGap.
Local Opaque upperP.
Definition exitF k := if rootDate k mod 4=?1 then FV else F1.
Definition growF k := if rootDate k mod 4=?1 then 2*upperP k+7 else 4*upperP k+11.
Lemma odd_cases m : m mod 2=1 -> m mod 4=1 \/ m mod 4=3.
Proof. intro M. pose proof (Nat.div_mod_eq m 4). pose proof (Nat.div_mod_eq m 2). pose proof (Nat.mod_upper_bound m 4 ltac:(lia)). lia. Qed.
Lemma root_slot k : 6<=k -> rootDate k mod 2=1 -> exists g b,slots k (rootDate k)=(fst (fst (fst (slots k (rootDate k)))),snd (fst (fst (slots k (rootDate k)))),Some g,b).
Proof.
 intros K Odd. destruct (odd_cases _ Odd) as [M|M].
 - destruct (lin3xu3_back.root_fee k K Odd M) as (g & S1 & _). rewrite S1. exists g,(@None N). reflexivity.
 - pose proof (lin3i24_root.third_slots k (rootDate k) ltac:(lia) (lin3x05_one.root_large k K) M) as S3. cbv zeta in S3. rewrite S3. do 2 eexists. reflexivity.
Qed.
Lemma mod4_two z : (0<=z)%Z -> (z mod 4=2)%Z -> rN (Z.to_N z)=2.
Proof. intros Z0 M. unfold lin3e105_skel.rN. apply Nat2Z.inj. rewrite N_nat_Z,N2Z.inj_mod,Z2N.id by lia. exact M. Qed.
Definition leanB k (X:list run) : list run := let P:=upperP k in let '(_,_,a,b):=slots k (rootDate k) in
 trailRuns [sixGap P] (lin3exi_walk.leanRear P (contact k) (lin3e716_rear.fall (low k) (contact k)) a b X).
Definition leanR k f : lin3xt2_prod.rootG := lin3xt2_prod.mkG (S (rootDate k)) (mk2 (rootDate k)) (leanB k) f.
End lin3xv9_fall.

Module lin3xw4b_read.
(* The next pass reads a slot whose register fell as a whole train after P/2 drops (15 A > 512 X, lin3xv9_deep.deepFall).
   The reading itself is lin3xz3_train.two_trains (two trains in a row); the numbers are lin3xv9_deep.deep_numbers.  
   train_slot : date 2 mod 4 (no older word): exit FV, residue 3, growth 2 P + 7;  date 0 mod 4 (older word): exit F1, growth 4 P + 11.  The exits are the other way round than on the strips (lin3xw4_read.read_slot). *)
Import lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone lin3e35_kap lin3e41_tow lin3e221_loop lin3e223_place lin3e525_tick lin3e659_bound lin3e671_law
 lin3e699_guard lin3e714_train lin3b1_jump lin3e35_hcr lin3e9_inv lin3e573_order lin3e668_law lin3e259_index lin3e257_measured lin3e227_upper
 lin3xv7_num lin3e774_residue lin3e775_walk lin3xu2_core lin3xu2_row lin3xu2_seed.
Local Open Scope list_scope. Local Open Scope nat_scope.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation rN := lin3e105_skel.rN.
Local Notation RegSz := lin3e38_sz.RegSz.
Local Notation ChSz := lin3e39_sz.ChSz.
Local Notation markFit := lin3xv7_read.markFit.
Local Notation endRes := lin3exi_bottom.endRes.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ tollL AP KR shortCost shortToken LpN.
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
Theorem train_slot mg g b y s : lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) -> trainRead P g b -> Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+4*P+13<=limit P -> lin3xu3_core.frontX 1 mg P y s ->
 exists o l e,lin3i03_meter.StepM s o l e /\ lin3i42_link.stateG (mg+1) (Pnx P) (frontT b,3) (y+growT P b) e /\
  forall R,den (leanBack P (P/2-1) x g (runsB P b R)) 0inf=o (den R 0inf).
Proof.
 intros R0 R1 (Fe & Rs) Y Lim Fr. pose proof fall_nums as Nm. pose proof (proj1 Rg) as Big. pose proof (lin3e38_sz.A_big P Rg) as Bg. change (4^Z.of_nat P)%Z with (scale P) in Bg.
 pose proof (Nat.div_mod_eq P 4) as D4. pose proof (Nat.div_mod_eq P 2) as D2. pose proof (Nat.mod_upper_bound P 2 ltac:(lia)) as B2.
 destruct (cascadeH P (P/2-1) x) as [ws [[[q n] T] v]] eqn:Ec. destruct Nm as (Len & N & Q & All & Rb & Rm & _).
 assert (Pn:(p4 (Pnx P)=65536*((scale P*scale P)*(scale P*scale P)))%Z) by apply lin3xu3_num.pnx_big.
 pose proof (scale_pos P) as X1. assert (Sq:(scale P<=scale P*scale P /\ scale P*scale P<=(scale P*scale P)*(scale P*scale P))%Z) by (split;(clear - Bg Rm X9;nia)).
 pose proof (lin3xu9_mark.scale_mono (P/2) P ltac:(lia)) as Hf. pose proof (scale_pos (P/2)) as H1.
 assert (Hs:p4 (P/2)=scale (P/2)) by apply lin3xv7_root.p4_scale.
 assert (Ld:Forall (markFit P) (dropped ((sixLabel P::ws)++[v]) (Z.of_nat (6*lin3k_phi.Lp q+2)))).
 { unfold dropped. apply Forall_app. split.
   - rewrite Forall_map. cbn [app]. constructor.
     + unfold lin3xv7_read.markFit,sixLabel. pose proof (lin3e17_law.LpN_Z P) as LP. fold (scale (S P)) in LP. rewrite scaleS in LP. lia.
     + eapply Forall_impl;[|exact All]. intros m Hm. cbv beta in Hm. unfold lin3xv7_read.markFit. lia.
   - constructor;[|constructor]. replace (Z.to_N (Z.of_nat (6*lin3k_phi.Lp q+2)-2)) with (lin3e525_tick.sixGap q) by (rewrite <-lin3xe3_bottom.six_as;lia). exact (lin3xx3_read.six_fit P (P/2) q (lin3xx3_fit.half_floor P ltac:(clear - Big;lia)) ltac:(clear - N Q;lia) ltac:(clear - N Q;lia)). }
 assert (Le:forall b0,endRes b0 (dropped ((sixLabel P::ws)++[v]) (Z.of_nat (6*lin3k_phi.Lp q+2)))=2).
 { intro b0. unfold dropped. rewrite lin3exi_bottom.endRes_snoc. replace (Z.to_N (Z.of_nat (6*lin3k_phi.Lp q+2)-2)) with (lin3e525_tick.sixGap q) by (rewrite <-lin3xe3_bottom.six_as;(clear;lia)). exact (lin3e111_int.six_res q). }
 assert (Ln:length (dropped ((sixLabel P::ws)++[v]) (Z.of_nat (6*lin3k_phi.Lp q+2)))=P/2+2) by (unfold dropped;rewrite length_app,length_map,length_app;cbn [length] in *;lia).
 set (ds:=dropped ((sixLabel P::ws)++[v]) (Z.of_nat (6*lin3k_phi.Lp q+2))) in *. destruct ds as [|g0 gs] eqn:Ed;[cbn [length] in Ln;lia|].
 set (r0:=Z.to_N (-T-8*Z.of_N (LpN q)-6)).
 assert (Rf:markFit P r0).
 { unfold lin3xv7_read.markFit,r0. rewrite Hs,Pn. clear - Rb Sq H1 X1. lia. }
 assert (Rz:(0<= -T-8*Z.of_N (LpN q)-6)%Z) by (clear - Rb H1;lia).
 destruct (lin3xz3_train.two_trains 1 P (P/2) (le_n 1) (lin3xx3_fit.half_floor P ltac:(clear - Big;lia)) q n g0 gs r0 g mg y s Ld Le ltac:(clear - B2 Big D2 D4 Len M4 N Q;lia) ltac:(clear - N;lia) ltac:(clear - B2 D2 D4 H1 Len Ln M4 Q Rb Rm;lia) Rf (lin3xv9_fall.mod4_two _ Rz Rm) Fe R0 R1 Y Lim Fr) as (o & l & e & Run & Mg & D).
 assert (Sh:forall X,leanBack P (P/2-1) x g X=trailRuns (g0::gs) (runsA q (Some r0) (runsA n (Some g) X))) by (intro X;unfold leanBack;rewrite Ec;fold ds;rewrite Ed;reflexivity).
 destruct b as [gf|].
 - destruct Rs as (Rm1 & Pb & Rb3). change (rN g) with (lin3e105_skel.rN g) in Mg. rewrite Rm1 in Mg.
   pose proof (lin3f27_link.limit_mono P (2*P+1) ltac:(lia)) as L2.
   assert (WE:lin3e723_train.wideEnough P (y+2*P+7)) by (unfold lin3e723_train.wideEnough;lia).
   destruct (lin3e734_frozen.variable_B (mg+1) P (y+2*P+7) e gf ltac:(unfold lin3f10_guard.rOK in R1;(clear - R1;lia)) Ch WE Pb Mg) as (f & Xo & F). rewrite Rb3 in F.
   do 2 eexists. exists f. split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ Run (lin3i03_meter.vobjXM_ok _ _ _ Xo))|]. split.
   + unfold lin3i42_link.stateG. cbn [fst snd frontT growT]. replace (y+(4*P+11)) with (y+2*P+7+lin3e20_zone.PEof P) by (unfold lin3e20_zone.PEof;lia). exact F.
   + intro X. rewrite Sh,D,lin3h97_link.frozen_view. reflexivity.
 - exists o,l,e. split;[exact Run|]. split;[|intro X;rewrite Sh;exact (D X)]. rewrite Rs in Mg. unfold growT. replace (y+(2*P+7)) with (y+2*P+7) by (clear;lia). exact Mg.
Qed.
End Train.
End lin3xw4b_read.
