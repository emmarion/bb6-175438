(* 3 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import b2_to_e25_far2 d44_to_e24_end_p1 e103_to_xv8_ftr e105_to_e107_skel e105_to_e707_train e110_to_h08_path e111_to_e612_bound
 e12_to_e17_bval e17_to_f74_low e184_to_e227_upper e202_to_i05_turn e20_to_ex5_tie e232_to_e493_land e239_to_e506_start e246_to_i25_sizes
 e259_to_i38_budget e26_to_e485_digits e27_to_xv8_fall e30_to_e40_chk e38_to_e772_index e39_to_e365_tight e39_to_w08_pow e445_to_i49_final
 e448_to_f23_slots e499_to_e512_hit e51_to_e93_frz e650_to_xv4_visit e674_to_i47_put e678_to_e716_rear e679_to_e695_base e714_to_x04_gap
 e734_to_x03_tape e735_to_xv5_poly e736_to_x05_slot e741_to_v11_wordall e766_to_xt2_walk e774_to_xf2_cut e775_to_xu2_fall e83_to_e89_tokj
 e84_to_e714_step ex7_to_xu3_back exi_to_exk_root exk_to_xt9_core exv_to_xy0_read f14_to_v16_word f17_to_h93_rows i03_to_v13_slot i03_to_zf0_contact
 i04_to_x47_face i24_to_x05_three v07_to_xb8_zeron w22_to_xh1_guard x11_to_xx1_num xd0_to_zg_restnum xf1_to_xz3_deep xi2_to_xt2_prod xv4_to_ya4_high0
 xv7_to_ya4_miss1 xv9_to_xw4b_read xv9_to_xx3_high xx3_to_xz3_train.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3xx3_fall.
(* An odd root above the ladder, for any floor f (lin3xx3_fit.floorOK): the walk after P - f drops (fall_walk), and the lean walk for toll - x >= 8 LpN f
   (lean_walk). *)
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
Local Notation p4 := lin3e93_sweep.p4.
Local Notation rN := lin3e105_skel.rN.
Local Notation sixGap := lin3e525_tick.sixGap.
Local Notation fitF := lin3xx3_fit.fitF.
Local Notation exitF := lin3xv9_fall.exitF.
Local Notation growF := lin3xv9_fall.growF.
Local Notation odd_cases := lin3xv9_fall.odd_cases.
Local Notation root_slot := lin3xv9_fall.root_slot.
Local Notation mod4_two := lin3xv9_fall.mod4_two.
Local Notation endRes := lin3exi_bottom.endRes.
Local Opaque upperP.
Theorem two_tape k f K n g0 gs r0 y s : let P:=upperP k in lin3xx3_fit.floorOK P f -> 6<=k -> rootDate k mod 2=1 -> Forall (fitF P f) (g0::gs) -> (forall b,endRes b (g0::gs)=2) -> 1<=K<=2*P -> f+1<=n<=P -> length (g0::gs)+K+n=2*P+2 ->
 fitF P f r0 /\ rN r0=2 -> Pnx P+36<=y -> y+4*P+13<=limit P -> lin3xu3_core.frontX 1 9 P y s ->
 exists o l e,lin3i03_meter.StepM s o l e /\ lin3i42_link.stateG 10 (Pnx P) (exitF k,3) (y+growF k) e /\
  forall X,den (let '(_,_,a,b):=slots k (rootDate k) in trailRuns (g0::gs) (runsA K (Some r0) (runsA n a (runsB P b X)))) 0inf=o (den X 0inf).
Proof.
 intros P Fo K7 Odd Fit Last Kb Nb Sum R0 Y Lim Fr. pose proof (root_date k K7) as Dt. pose proof (lin3x05_one.root_large k K7) as L12.
 destruct (lin3xv7_root.root_nums k K7 Odd) as (Rg & Ch & M4 & _). fold P in Rg,Ch,M4. pose proof (proj1 Rg) as Big. pose proof (lin3e38_sz.A_big P Rg) as Bg. change (4^Z.of_nat P)%Z with (scale P) in Bg.
 pose proof (lin3xx3_fit.floor_le P f Fo) as Hf. rewrite (lin3xv7_root.p4_scale P) in Hf.
 assert (Ar:lin3xu3_core.frontX 1 9 P y s) by exact Fr.
 assert (Rk:lin3f10_guard.rOK 9 /\ lin3f10_guard.rOK (9+1)) by (unfold lin3f10_guard.rOK;(clear;lia)).
 unfold exitF,growF. fold P. destruct (odd_cases _ Odd) as [M|M];rewrite M;cbn [Nat.eqb].
 - destruct (lin3xu3_back.root_fee k K7 Odd M) as (g & S1 & ((Fl & Fu) & Fr3)). fold P in Fl,Fu. rewrite S1.
   assert (Fe:fitF P f g) by (unfold lin3xx3_fit.fitF;split;[nia|exact Fu]).
   destruct (lin3xz3_train.two_trains 1 P f (le_n 1) Fo K n g0 gs r0 g 9 y s Fit Last Kb Nb Sum (proj1 R0) (proj2 R0) Fe (proj1 Rk) (proj2 Rk) ltac:(lia) Lim Ar) as (o & l & e & Run & Mg & D).
   exists o,l,e. split;[exact Run|]. split;[rewrite Fr3 in Mg;replace (y+(2*P+7)) with (y+2*P+7) by lia;exact Mg|]. intro X. exact (D _).
 - destruct (lin3i24_root.third_facts k (rootDate k) K7 Dt L12 M) as (L & Pr). pose proof (lin3i24_root.third_slots k (rootDate k) ltac:(lia) L12 M) as S3. cbv zeta in S3. fold P in S3,Pr,L.
   match type of S3 with _=(_,_,Some ?a,Some ?b) => set (g:=a) in *;set (gf:=b) in * end. rewrite S3.
   destruct Pr as (((Ya & Yb) & Yr) & Pb & _ & Rb).
   assert (N0:(0<=p4 (Pnx P))%Z) by exact (lin3f27_link.p4_nonneg _).
   assert (Fe:fitF P f g) by (unfold lin3xx3_fit.fitF;rewrite (lin3xv7_root.p4_scale P) in Ya;lia).
   destruct (lin3xz3_train.two_trains 1 P f (le_n 1) Fo K n g0 gs r0 g 9 y s Fit Last Kb Nb Sum (proj1 R0) (proj2 R0) Fe (proj1 Rk) (proj2 Rk) ltac:(clear - P Y;lia) Lim Ar) as (o & l & e & Run & Mg & D).
   change (rN g) with (lin3e105_skel.rN g) in Mg. rewrite Yr in Mg.
   pose proof (lin3f27_link.limit_mono P (2*P+1) ltac:(lia)) as L2.
   assert (WE:lin3e723_train.wideEnough P (y+2*P+7)) by (unfold lin3e723_train.wideEnough;(clear - Big L L2 Lim P Y;lia)).
   destruct (lin3e734_frozen.variable_B (9+1) P (y+2*P+7) e gf ltac:(lia) Ch WE Pb Mg) as (fe & Xo & F). rewrite Rb in F.
   do 2 eexists. exists fe. split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ Run (lin3i03_meter.vobjXM_ok _ _ _ Xo))|]. split.
   + unfold lin3i42_link.stateG. cbn [fst snd]. replace (y+(4*P+11)) with (y+2*P+7+PEof P) by (unfold PEof;lia). exact F.
   + intro X. rewrite D,lin3h97_link.frozen_view. reflexivity.
Qed.
(* ---- 512 X < 15 A : after P - f drops *)
Definition fallB k f (X:list run) : list run := let P:=upperP k in let '(_,_,a,b):=slots k (rootDate k) in
 match a with Some g => leanBack P (P-f-1) (contact k) g (runsB P b X) | None => [] end.
Definition fallAt k f : Prop := (AP (upperP k)<contact k<tollL (upperP k) /\ contact k<=9*scale (upperP k) /\ 512*scale (upperP k)<15*lin3e772_index.chargeAt (upperP k) (contact k))%Z /\ lin3xx3_deep.deepFall (upperP k) f (contact k).
Theorem fall_numbers k f : let P:=upperP k in lin3xx3_fit.floorOK P f -> 6<=k -> rootDate k mod 2=1 -> k+5+(P-f)<P -> fallAt k f ->
 let '(ws,(q,n,T,v)):=cascadeH P (P-f-1) (contact k) in
 length (sixLabel P::ws)=P-f /\ f+1<=n<=P /\ q+n=P+f /\ Forall (fun m=>scale f+2<=m<=64*(scale P*scale P))%Z (ws++[v]) /\
 (scale f<= -T-8*Z.of_N (LpN q)-6<=64*(scale P*scale P))%Z /\ ((-T-8*Z.of_N (LpN q)-6) mod 4=2)%Z /\ fellAll q T.
Proof.
 intros P Fo K Odd J ((Pr & Hx & Hi) & Deep). fold P in Pr,Hx,Hi,Deep. destruct (lin3xv7_root.root_nums k K Odd) as (Rg & _ & M4 & _ & X0). fold P in Rg,M4.
 pose proof (lin3xv9_high.past_slot k K Odd Pr Hx) as Ps. destruct (lin3xv9_high.high_slot k K Odd Ps) as (a & b & G & Sl). fold P in Sl.
 pose proof (lin3xe3_root.root_residue k (rootDate k) K (root_date k K) Odd) as Res. pose proof (lin3xu2_enter.windowed_root k (contact k) ltac:(lia) Res) as W. change (lin3e38_lvl.PL k 1) with P in W.
 exact (lin3xx3_deep.deep_numbers P f (k+5) (contact k) a b G Fo Rg M4 ltac:(clear - K;lia) J (lin3xu9_cast.fam_windowed P (k+5) _ W) Sl Hi (conj X0 Hx) Deep).
Qed.
Definition fallR k f fr : lin3xt2_prod.rootG := lin3xt2_prod.mkG (S (rootDate k)) (mk2 (rootDate k)) (fallB k f) fr.
Theorem fall_walk n0 z mm f : let k:=level (S n0) in let P:=upperP k in lin3xx3_fit.floorOK P f -> k=z+7 -> (64<=lin3e83_law.pK k)%Z -> 2*(8*k+64)<=rootDate k -> rootDate k mod 2=1 -> k+5+(P-f)<P -> fallAt k f ->
 lin3xs4_parts.Vis n0 mm -> lin3xt2_prod.WalkG n0 mm (fallR k f (exitF k)).
Proof.
 intros k P Fo Kz P64 BigC Odd J Fa V. assert (K:6<=k) by lia. pose proof (fall_numbers k f Fo K Odd J Fa) as Nm. fold P in Nm. pose proof Fo as (_ & Fl1 & Fl2 & _). assert (Fl3:2*f<=P) by (pose proof (Nat.div_mod_eq P 2);lia). destruct (lin3xv7_root.root_nums k K Odd) as (Rg & _ & M4 & _). fold P in Rg,M4. pose proof (proj1 Rg) as Big. pose proof (Nat.div_mod_eq P 4) as D4.
 pose proof (Nat.div_mod_eq P 2) as D2. pose proof (Nat.mod_upper_bound P 2 ltac:(lia)) as B2.
 apply (lin3xv9_walk.walk_over n0 z mm (fallB k f) (exitF k) (growF k) Kz P64 BigC Odd (proj1 (proj1 Fa)) ltac:(fold k P;unfold growF;fold P;destruct (rootDate k mod 4=?1);(clear - Big D4 Fl3 M4 P;lia)));[|exact V]. fold k P.
 intros y s Y Lim Fr. destruct (root_slot k K Odd) as (g & b & Sg).
 destruct (cascadeH P (P-f-1) (contact k)) as [ws [[[q n] T] v]] eqn:Ec. destruct Nm as (Len & N & Q & All & Rb & Rm & _).
 assert (Pn:(p4 (Pnx P)=65536*((scale P*scale P)*(scale P*scale P)))%Z) by apply lin3xu3_num.pnx_big.
 pose proof (scale_pos P) as X1. assert (Sq:(scale P<=scale P*scale P /\ scale P*scale P<=(scale P*scale P)*(scale P*scale P))%Z) by (split;(clear - Big D4 Fl3 J M4 P Rm X1 k; nia)).
 pose proof (lin3xu9_mark.scale_mono f P ltac:((clear - Big Fl3 P; lia))) as Hf. pose proof (scale_pos f) as H1.
 assert (Hs:p4 f=scale f) by apply lin3xv7_root.p4_scale.
 assert (Ld:Forall (fitF P f) (dropped ((sixLabel P::ws)++[v]) (Z.of_nat (6*lin3k_phi.Lp q+2)))).
 { unfold dropped. apply Forall_app. split.
   - rewrite Forall_map. cbn [app]. constructor.
     + unfold lin3xx3_fit.fitF,sixLabel. pose proof (lin3e17_law.LpN_Z P) as LP. fold (scale (S P)) in LP. rewrite scaleS in LP. lia.
     + eapply Forall_impl;[|exact All]. intros m Hm. cbv beta in Hm. unfold lin3xx3_fit.fitF. clear - Big Fl3 H1 Hm Hs P Pn Sq X1;lia.
   - constructor;[|constructor]. replace (Z.to_N (Z.of_nat (6*lin3k_phi.Lp q+2)-2)) with (sixGap q) by (rewrite <-lin3xe3_bottom.six_as;(clear - Big Fl3 P;lia)). exact (lin3xx3_read.six_fit P f q Fo ltac:(clear - Big Fl3 N P Q;lia) ltac:(clear - Big Fl3 N P Q;lia)). }
 assert (Le:forall b0,endRes b0 (dropped ((sixLabel P::ws)++[v]) (Z.of_nat (6*lin3k_phi.Lp q+2)))=2).
 { intro b0. unfold dropped. rewrite lin3exi_bottom.endRes_snoc. replace (Z.to_N (Z.of_nat (6*lin3k_phi.Lp q+2)-2)) with (sixGap q) by (rewrite <-lin3xe3_bottom.six_as;(clear - Big Fl3 P;lia)). exact (lin3e111_int.six_res q). }
 assert (Ln:length (dropped ((sixLabel P::ws)++[v]) (Z.of_nat (6*lin3k_phi.Lp q+2)))=P-f+2) by (unfold dropped;rewrite length_app,length_map,length_app;cbn [length] in *;(clear - Big Fl3 Len P;lia)).
 set (ds:=dropped ((sixLabel P::ws)++[v]) (Z.of_nat (6*lin3k_phi.Lp q+2))) in *. destruct ds as [|g0 gs] eqn:Ed;[cbn [length] in Ln;lia|].
 set (r0:=Z.to_N (-T-8*Z.of_N (LpN q)-6)).
 assert (Rf:fitF P f r0).
 { unfold lin3xx3_fit.fitF,r0. rewrite Hs,Pn. clear - Rb Sq H1 X1. lia. }
 assert (Rz:(0<= -T-8*Z.of_N (LpN q)-6)%Z) by (clear - Rb H1;lia).
 destruct (two_tape k f q n g0 gs r0 y s Fo K Odd Ld Le ltac:(fold P;(clear - Big Fl1 N P Q; lia)) ltac:(fold P;(clear - N P; lia)) ltac:(fold P;(clear - Big Fl3 Ln P Q; lia)) (conj Rf (mod4_two _ Rz Rm)) Y Lim Fr) as (o & l & e & Run & Mg & D).
 exists o,l,e. split;[exact Run|]. split;[exact Mg|]. intro X. rewrite <-(D X). unfold fallB. cbv zeta. fold P. rewrite Sg. unfold leanBack. rewrite Ec. fold ds. rewrite Ed. reflexivity.
Qed.
(* ---- 8.67 X <= x, toll - x >= 8 LpN f : no drop *)
Definition leanAt k f : Prop := let P:=upperP k in let x:=contact k in (867*scale P<=100*x /\ x+8*Z.of_N (LpN f)<=tollL P)%Z.
Section Lead.
Variables (P f K:nat) (x:Z).
Hypothesis Fo : lin3xx3_fit.floorOK P f.
Hypothesis Rg : lin3e38_sz.RegSz P.
Hypothesis Lo : (867*scale P<=100*x)%Z.
Hypothesis Hi : (x+8*Z.of_N (LpN f)<=tollL P)%Z.
Hypothesis KP : 1<=K<P.
Hypothesis Dk : (0<=lin3e108_end.UKg K-(lin3e108_end.UKg P-x))%Z.
Local Notation D := (tollL P-x)%Z.
Lemma lead_nums : (scale f<=D /\ 1000*D<=1997*scale P /\ 1000*scale f<=scale P /\ 3*Z.of_N (LpN P)=4*scale P-1 /\ 1000000<=scale P)%Z /\ f<K.
Proof.
 pose proof Fo as (_ & Fl1 & Fl2 & _). assert (Fl3:2*f<=P) by (pose proof (Nat.div_mod_eq P 2);lia).
 pose proof (lin3e38_sz.UK_R P Rg) as TE. pose proof (lin3e38_sz.L_A P Rg) as LA. pose proof (lin3e38_sz.n_A P Rg) as NA. pose proof (lin3e38_sz.A_big P Rg) as Bg. pose proof (proj1 Rg) as Big.
 change (4^Z.of_nat P)%Z with (scale P) in *. assert (TE':tollL P=(8*Z.of_N (LpN P)-3*Z.of_nat P-4)%Z) by exact TE.
 pose proof (lin3e17_law.LpN_Z f) as Lh. fold (scale (S f)) in Lh. rewrite scaleS in Lh. pose proof (scale_pos f) as H1.
 pose proof (lin3xu9_mark.scale_mono (f+5) P ltac:(lia)) as M. rewrite scale_add in M. change (scale 5) with 1024%Z in M.
 split;[lia|]. destruct (le_lt_dec K f) as [H|H];[exfalso|exact H].
 rewrite <-(lin3xe3_num.toll_U P),(lin3e108_end.UKg_gen K ltac:(lia)) in Dk.
 pose proof (lin3e17_law.LpN_Z K) as Lk. fold (scale (S K)) in Lk. pose proof (lin3xu9_mark.scale_mono (S K) (S f) ltac:(lia)) as M2. rewrite (scaleS f) in M2. lia.
Qed.
Lemma lead_fit : Forall (fitF P f) (lin3exi_bottom.leadU P K x) /\ length (lin3exi_bottom.leadU P K x)=P-K+2 /\ (forall b,endRes b (lin3exi_bottom.leadU P K x)=2).
Proof.
 destruct lead_nums as ((A & B & C & L & G) & Kh). pose proof (proj1 Rg) as Big. pose proof Fo as (_ & Fl1 & Fl2 & _). assert (Fl3:2*f<=P) by (pose proof (Nat.div_mod_eq P 2);lia).
 assert (Pn:(p4 (Pnx P)=65536*((scale P*scale P)*(scale P*scale P)))%Z) by apply lin3xu3_num.pnx_big.
 assert (Sq:(scale P<=scale P*scale P /\ scale P*scale P<=(scale P*scale P)*(scale P*scale P))%Z) by (split;(clear - B G Hi L;nia)).
 unfold lin3exi_bottom.leadU,lin3e108_l1.leanGs. split;[|split].
 - constructor;[exact (lin3xx3_read.six_fit P f P Fo ltac:(lia) (le_n _))|]. apply Forall_app. split.
   + rewrite Forall_map. apply Forall_rev. unfold lin3e24_law.frB. rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I.
     replace (N.of_nat (6*lin3k_phi.Lp (K+i)+2)-2)%N with (sixGap (K+i)) by (rewrite <-lin3xe3_bottom.six_as;(clear - I KP;lia)). exact (lin3xx3_read.six_fit P f (K+i) Fo ltac:(lia) ltac:(lia)).
   + constructor;[unfold lin3xx3_fit.fitF;rewrite (lin3xv7_root.p4_scale f);lia|]. constructor;[|constructor]. rewrite lin3xe3_bottom.six_as. exact (lin3xx3_read.six_fit P f K Fo ltac:(clear - Kh;lia) ltac:(clear - KP;lia)).
 - cbn [length]. rewrite length_app,length_map,length_rev. unfold lin3e24_law.frB. rewrite length_map,length_seq. cbn [length]. lia.
 - intro b. cbn [lin3exi_bottom.endRes]. rewrite (app_assoc _ [_] [_]:_ ++ [(Z.to_N (3*D+14)-2)%N;N.of_nat (6*lin3k_phi.Lp K)]=_). rewrite lin3exi_bottom.endRes_snoc,lin3xe3_bottom.six_as. exact (lin3e111_int.six_res K).
Qed.
Lemma lead_rest : fitF P f (Z.to_N (Z.of_N (sixGap P)-4*D-12)) /\ rN (Z.to_N (Z.of_N (sixGap P)-4*D-12))=2.
Proof.
 destruct lead_nums as ((A & B & C & L & G) & Kh).
 assert (Pn:(p4 (Pnx P)=65536*((scale P*scale P)*(scale P*scale P)))%Z) by apply lin3xu3_num.pnx_big.
 assert (Sq:(scale P<=scale P*scale P /\ scale P*scale P<=(scale P*scale P)*(scale P*scale P))%Z) by (split;(clear - B G Hi L;nia)).
 pose proof (lin3xe3_num.six_val P) as S6. split.
 - unfold lin3xx3_fit.fitF. rewrite (lin3xv7_root.p4_scale f). lia.
 - unfold lin3e105_skel.rN. apply Nat2Z.inj. rewrite N_nat_Z,N2Z.inj_mod,Z2N.id by lia. change (Z.of_N 4) with 4%Z.
   pose proof (lin3e111_int.six_res P) as R. unfold lin3e105_skel.rN in R. apply (f_equal Z.of_nat) in R.
   rewrite N_nat_Z,N2Z.inj_mod in R. change (Z.of_N 4) with 4%Z in R. fold (sixGap P) in R.
   replace (Z.of_N (sixGap P)-4*D-12)%Z with (Z.of_N (sixGap P)+(-D-3)*4)%Z by ring. rewrite Z_mod_plus_full. exact R.
Qed.
End Lead.
Lemma lean_nums k f : 6<=k -> rootDate k mod 2=1 -> leanAt k f -> let P:=upperP k in let K:=lin3e716_rear.fall (low k) (contact k) in
 lin3exi_root.roomy k /\ (AP P<contact k<tollL P)%Z /\ 1<=K<P /\ (0<=lin3e108_end.UKg K-(lin3e108_end.UKg P-contact k))%Z.
Proof.
 intros K7 Odd (Lo & Hi) P K. fold P in Lo,Hi. destruct (lin3xv7_root.root_nums k K7 Odd) as (Rg & _). fold P in Rg.
 pose proof (lin3e38_sz.UK_R P Rg) as TE. pose proof (lin3e38_sz.L_A P Rg) as LA. pose proof (lin3e38_sz.n_A P Rg) as NA. pose proof (lin3e38_sz.A_big P Rg) as Bg.
 change (4^Z.of_nat P)%Z with (scale P) in *. assert (TE':tollL P=(8*Z.of_N (LpN P)-3*Z.of_nat P-4)%Z) by exact TE.
 pose proof (lin3e17_law.LpN_Z f) as Lh. fold (scale (S f)) in Lh. rewrite scaleS in Lh. pose proof (scale_pos f) as H1.
 assert (Rm:lin3exi_root.roomy k) by (unfold lin3exi_root.roomy,lin3xe3_num.overrun;fold P;rewrite lin3xe3_num.six_val;lia).
 pose proof (lin3exi_root.room_over P _ (lin3xe3_root.big_up k K7) (proj2 Rm)) as R3.
 destruct (proj2 (lin3e695_drop.aligned_drop (low k) _ (lin3e695_base.root_lined k K7) (lin3xe3_root.root_residue k _ K7 (root_date k K7) Odd) (conj R3 (proj1 Rm)))) as (A & A2 & _).
 split;[exact Rm|]. split;[exact (conj R3 (proj1 Rm))|]. exact (conj A A2).
Qed.
Local Notation leanB_ := lin3xv9_fall.leanB.
Local Notation leanR := lin3xv9_fall.leanR.
Theorem lean_walk n0 z mm f : let k:=level (S n0) in lin3xx3_fit.floorOK (upperP k) f -> k=z+7 -> (64<=lin3e83_law.pK k)%Z -> 2*(8*k+64)<=rootDate k -> rootDate k mod 2=1 -> leanAt k f ->
 lin3xs4_parts.Vis n0 mm -> lin3xt2_prod.WalkG n0 mm (leanR k (exitF k)).
Proof.
 intros k Fo Kz P64 BigC Odd La V. assert (K:6<=k) by lia. destruct (lean_nums k f K Odd La) as (_ & Cap & Kb & Dk). set (P:=upperP k) in *. set (j:=lin3e716_rear.fall (low k) (contact k)) in *.
 destruct (lin3xv7_root.root_nums k K Odd) as (Rg & _). fold P in Rg. pose proof (proj1 Rg) as Big. destruct La as (Lo & Hi). fold P in Lo,Hi.
 apply (lin3xv9_walk.walk_over n0 z mm (leanB_ k) (exitF k) (growF k) Kz P64 BigC Odd Cap ltac:(fold k P;unfold growF;fold P;destruct (rootDate k mod 4=?1);lia));[|exact V]. fold k P.
 intros y s Y Lim Fr. destruct (lead_fit P f j (contact k) Fo Rg Lo Hi Kb Dk) as (Fit & Ln & Le). pose proof (lead_rest P f j (contact k) Fo Rg Lo Hi Kb Dk) as R0.
 assert (E:lin3exi_bottom.leadU P j (contact k)=sixGap P::lin3e108_l1.leanGs j (P-j-1) (Z.to_N (3*(tollL P-contact k)+14))) by reflexivity.
 rewrite E in Fit,Ln,Le. set (gs:=lin3e108_l1.leanGs j (P-j-1) (Z.to_N (3*(tollL P-contact k)+14))) in *. set (r0:=Z.to_N (Z.of_N (sixGap P)-4*(tollL P-contact k)-12)) in *.
 assert (Hh:f+1<=P<=P) by (destruct Fo as (_ & ? & ? & _);pose proof (Nat.div_mod_eq P 2);lia).
 assert (Sum:length (sixGap P::gs)+j+P=2*P+2) by (rewrite Ln;clear - Kb;lia).
 assert (Kc:1<=j<=2*P) by (clear - Kb;lia).
 destruct (two_tape k f j P (sixGap P) gs r0 y s Fo K Odd Fit Le Kc Hh Sum R0 Y Lim Fr) as (o & l & e & Run & Mg & D).
 exists o,l,e. split;[exact Run|]. split;[exact Mg|]. intro X. rewrite <-(D X). unfold lin3xv9_fall.leanB. cbv zeta. fold P j. destruct (slots k (rootDate k)) as [[[m G] a] b].
 rewrite (lin3exi_bottom.rear_shape P j (contact k) a b X),E. reflexivity.
Qed.
End lin3xx3_fall.

Module lin3xx4_read.
(* The missing root at an even date, lean rear: the reading with the floor f (lin3xx3_fit.floorOK), for contacts with 867 X <= 100 x and x + 8 LpN f <=
   toll. The markers come from lin3xx3_fall.lead_fit. *)
Import lin3b2_rle lin3e17_val lin3e20_zone lin3e51_sweepv lin3e35_hcr lin3e105_skel lin3e111_marg lin3e123_tg lin3e227_upper lin3e525_tick
 lin3e707_cost lin3e714_reserve lin3e714_step lin3e714_train lin3e718_object lin3e93_sweep lin3f10_guard lin3f23_read lin3f27_link lin3h97_link
 lin3i03_meter lin3i42_link lin3xt2_read.
Local Notation Lp := lin3k_phi.Lp.
Local Notation endRes := lin3exi_bottom.endRes.
Local Opaque p4 BQ.
Section Read.
Variables (P f K:nat) (x:Z).
Hypothesis Fo : lin3xx3_fit.floorOK P f.
Hypothesis Rg0 : lin3e38_sz.RegSz P.
Hypothesis Big : 976<=P.
Hypothesis Lo : (3*lin3e227_upper.tollL P-3*x<=8*4^Z.of_nat P+100*Z.of_nat P)%Z.
Hypothesis Hi : (867*4^Z.of_nat P<=100*x)%Z.
Hypothesis HiF : (x+8*Z.of_N (lin3b1_jump.LpN f)<=tollL P)%Z.
Hypothesis KP : 1<=K<P.
Hypothesis Dk : (0<=lin3e108_end.UKg K-(lin3e108_end.UKg P-x))%Z.
Local Notation D := (tollL P-x)%Z.
Local Notation t := (Z.to_N (3*D+14)).
Local Notation leadU := (lin3exi_bottom.leadU P K x).
Definition tailGs : list N := lin3e108_l1.leanGs K (P-K-1) t.
Lemma tail_ok : Forall (fun h=>(p4 f<=Z.of_N h<=64*p4 (Pnx P))%Z) (sixGap P::tailGs) /\ length tailGs=P-K+1 /\ (forall b,endRes b tailGs=2).
Proof.
 destruct (lin3xx3_fall.lead_fit P f K x Fo Rg0 Hi HiF KP Dk) as (Fl & _ & _). split;[exact Fl|].
 unfold tailGs,lin3e108_l1.leanGs. split.
 - rewrite length_app,length_map,length_rev. unfold lin3e24_law.frB. rewrite length_map,length_seq. cbn [length]. lia.
 - intro b. rewrite (app_assoc _ [_] [_]:_ ++ [(t-2)%N;N.of_nat (6*Lp K)]=_). rewrite lin3exi_bottom.endRes_snoc,lin3xe3_bottom.six_as. exact (lin3e111_int.six_res K).
Qed.
Variable (G:N).
Hypothesis KRb : (4^Z.of_nat P<=lin3e9_unit.KR P)%Z.
Hypothesis Gl : (lin3e9_unit.KR P+tollL P<=Z.of_N G)%Z.
Hypothesis Gh : (Z.of_N G<=64*p4 (Pnx P))%Z.
Local Notation g := (Z.to_N (Z.of_N G-4*D-12)).
Lemma rest_even : (p4 f<=Z.of_N g<=64*p4 (Pnx P))%Z /\ rN g=rN G.
Proof.
 destruct (lin3exi_bottom.size_facts P Big) as (w & E & Ew & Wp & T1 & T2 & S0). rewrite <-p4_eq in Lo,Hi,KRb. pose proof (lin3xx3_fit.floor_le P f Fo) as FL.
 split;[lia|]. unfold rN. apply Nat2Z.inj. rewrite !N_nat_Z,!N2Z.inj_mod,Z2N.id by (clear - E Ew Gl Hi KRb S0 T2 Wp;lia). change (Z.of_N 4) with 4%Z.
 replace (Z.of_N G-4*D-12)%Z with (Z.of_N G+(-D-3)*4)%Z by ring. apply Z_mod_plus_full.
Qed.
Lemma shape_even b T : trailRuns [sixGap P] (lin3xt2_walk.leanRearG P x G K None b T)=trailRuns leadU (runsA K (Some g) (runsB P b T)).
Proof. reflexivity. Qed.
Definition arrives mg q s : Prop := stateG mg P (FE,3) q s \/ stateG mg P (FV,3) (S q) s.
Theorem read_lead mg q s : rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+3*P+12<=limit P -> arrives mg q s ->
 exists e,vobj s (OA (leadU++dtsN K) g)=Some e /\ margin (mg+1) (p4 (Pnx P)) KV 1 (q+P+5) (rN G) e.
Proof.
 intros R0 R1 Q Lim H. set (C:=Pnx P) in *.
 destruct tail_ok as (Fl0 & Ll & Lr). pose proof (Forall_inv Fl0) as S1. pose proof (Forall_inv_tail Fl0) as Fl. destruct rest_even as (Gg & Rg). pose proof (lin3xx3_fit.floor_le P f Fo) as FL.
 fold C in Gg,S1,Fl. set (gg:=g) in *. set (w:=p4 f) in *. assert (W0:(0<=w)%Z) by (unfold w;apply p4_nonneg).
 assert (R:(1<=mg+1)%Z) by (unfold rOK in R1;lia).
 assert (Q64:64<=q) by (unfold C,Pnx in Q;lia).
 assert (Mono:(p4 P<=p4 C)%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;unfold C,Pnx;lia).
 assert (Y1:(64<=p4 C)%Z) by exact (lin3e714_train.big_price C ltac:(unfold C,Pnx;lia)).
 assert (Cost:forall j,j<=3*P+12 -> (BQ (q+j)<=w)%Z).
 { intros j J. exact (lin3xx3_fit.cost_f P f (q+j) Fo ltac:(clear - J KP Lim;lia)). }
 pose proof (limit_mono P C ltac:(unfold C,Pnx;lia)) as LC.
 pose proof (Cost 0 ltac:(lia)) as C0. rewrite Nat.add_0_r in C0. pose proof (Cost 1 ltac:(lia)) as C1. rewrite Nat.add_1_r in C1.
 assert (Mk:exists a,vmk s (sixGap P)=Some a /\ margin (mg+1) (p4 C) KE 1 (S q) 2 a).
 { destruct H as [H|H];unfold stateG in H;cbn [fst snd fK sH] in H.
   - pose proof (lift_any mg (p4 P) C KE 1 q 3 s R0 (p4_nonneg P) ltac:(unfold C,Pnx in Q|-*;lia) H) as H1.
     destruct (lin3xe3_bottom.mark_any (mg+1) (p4 C) 1 q 3 s (sixGap P) R H1 ltac:(clear - C C0 FL Gg KP Mono Y1 gg w;lia) Y1 Q64 ltac:(clear - C C0 Gg KP S1 gg w;lia) ltac:(clear - C S1 w;lia)) as (a & E & V).
     unfold sixGap in V. rewrite lin3e111_int.six_res in V. exists a. exact (conj E V).
   - pose proof (lift_any mg (p4 P) C KV 1 (S q) 3 s R0 (p4_nonneg P) ltac:(unfold C,Pnx in Q|-*;lia) H) as H1.
     destruct (lin3v13_slot.rejoin_any (mg+1) (p4 C) 1 (S q) s (sixGap P) R Y1 ltac:(clear - C C1 FL Gg KP Mono Y1 gg w;lia) ltac:(clear - Q64;lia) H1 ltac:(clear - C C1 Gg KP S1 gg w;lia) ltac:(clear - C KP S1 Y1 w;lia)) as (a & E & V).
     unfold sixGap in V. rewrite lin3e111_int.six_res in V. exists a. exact (conj E V). }
 destruct Mk as (a & E0 & H0).
 destruct (lin3exi_bottom.marks (mg+1) (p4 C) 1 w tailGs R Y1 ltac:(clear - C FL Gg KP Mono Y1 gg w;lia)
   Fl (S q) 2 a ltac:(clear - Q64;lia) ltac:(intros j J;replace (S q+j) with (q+S j) by (clear;lia);apply Cost;(clear - Big J KP Ll;lia)) H0) as (s1 & E1 & H1).
 rewrite Ll,Lr in H1.
 destruct (scale_six (mg+1) C KE 1 K R ltac:(unfold C,Pnx;(clear - Big KP;lia)) ltac:(discriminate) ltac:(unfold C,Pnx;(clear - Big KP;lia)) (S q+(P-K+1)) s1 ltac:(clear - KP Q64;lia) ltac:(clear - Big C KP LC Lim;lia) H1) as (s2 & E2 & H2).
 replace (S q+(P-K+1)+K) with (q+(P+2)) in H2 by lia. pose proof (Cost (P+2) ltac:(lia)) as C2.
 destruct (bank_end (mg+1) (p4 C) KE 1 (q+(P+2)) s2 gg KV 1 (3+(q+(P+2))) R ltac:(clear - C C2 FL Gg KP Mono Y1 gg w;lia) Y1 ltac:(clear - Big KP Q64;lia) ltac:(discriminate) H2 ltac:(clear - C C2 Gg KP gg w;lia) ltac:(clear - C Gg gg w;lia) eq_refl) as (s3 & E3 & H3).
 rewrite Rg in H3. replace (3+(q+(P+2))) with (q+P+5) in H3 by lia.
 exists s3. split;[|exact H3]. unfold lin3exi_bottom.leadU. fold tailGs. cbn [vobj app vtrain]. rewrite E0,vtrain_app,E1,E2. exact E3.
Qed.
Definition wordOK (b:option N) : Prop := match b with
 | None => rN G=3
 | Some sv => rN G=1 /\ lin3e723_intro.priceB P sv /\ lin3e39_sz.ChSz P /\ lin3e723_intro.residueB P sv=3 end.
Definition growE (b:option N) : nat := match b with None => P+5 | Some _ => 3*P+9 end.
Theorem read_even mg b q s : rOK mg -> rOK (mg+1) -> wordOK b -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+3*P+12<=limit P -> arrives mg q s ->
 exists obj len e,StepM s obj len e /\ stateG (mg+1) (Pnx P) (frontE b,3) (q+growE b) e /\
  forall T,den (trailRuns [sixGap P] (lin3xt2_walk.leanRearG P x G K None b T)) 0inf=obj (den T 0inf).
Proof.
 intros R0 R1 W Q Lim H. destruct (read_lead mg q s R0 R1 Q Lim H) as (e & O & M). destruct b as [sv|];cbn [wordOK frontE growE] in *.
 - destruct W as (Rg & Pb & Ch & Rb). rewrite Rg in M.
   pose proof (limit_mono P (2*P+1) ltac:(lia)) as L2.
   assert (WE:lin3e723_train.wideEnough P (q+P+5)) by (unfold lin3e723_train.wideEnough;lia).
   destruct (lin3e734_frozen.variable_B (mg+1) P (q+P+5) e sv ltac:(unfold rOK in R1;lia) Ch WE Pb M) as (fe & X & F).
   rewrite Rb in F. do 2 eexists. exists fe.
   split;[exact (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ O) (vobjXM_ok _ _ _ X))|].
   split;[unfold stateG;cbn [fst snd fK sH];replace (q+(3*P+9)) with (q+P+5+PEof P) by (unfold PEof;lia);exact F|].
   intro T. rewrite shape_even,(view_unit leadU K g _ ltac:(lia)),frozen_view. reflexivity.
 - rewrite W in M. do 2 eexists. exists e. split;[exact (fullM_motion _ _ _ _ O)|].
   split;[unfold stateG;cbn [fst snd fK sH];replace (q+(P+5)) with (q+P+5) by lia;exact M|].
   intro T. rewrite shape_even. exact (view_unit leadU K g T ltac:(lia)).
Qed.
End Read.
End lin3xx4_read.

Module lin3xz4_read.
(* The lean rear of a row read with the floor f (lin3xx3_fit.floorOK), for x + 8 LpN f <= toll and 867 X <= 100 x. The markers of the lean train come
   from lin3xx3_fall.lead_fit. Any slot fields (a, b). slot_leanF : in the form lin3xx7_law.slotRead. *)
Import lin3b2_rle lin3e17_val lin3e20_zone lin3e51_sweepv lin3e35_hcr lin3e105_skel lin3e111_marg lin3e123_tg lin3e227_upper lin3e525_tick
 lin3e707_cost lin3e714_reserve lin3e714_step lin3e714_train lin3e718_object lin3e93_sweep lin3f10_guard lin3f23_read lin3f27_link lin3h97_link
 lin3i03_meter lin3i42_link.
Local Notation Lp := lin3k_phi.Lp.
Local Notation endRes := lin3exi_bottom.endRes.
Local Opaque p4 BQ.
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
 assert (M:(p4 f<=p4 (P-10))%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;(clear - Big F2 H2;lia)). rewrite Z2N.id by lia. lia.
Qed.
Lemma rest_res : rN g=rN G.
Proof.
 pose proof (p4_nonneg (P-10)) as N0.
 unfold rN. apply Nat2Z.inj. rewrite !N_nat_Z,!N2Z.inj_mod,Z2N.id by lia. change (Z.of_N 4) with 4%Z.
 replace (Z.of_N G-4*D-12)%Z with (Z.of_N G+(-D-3)*4)%Z by ring. apply Z_mod_plus_full.
Qed.
Lemma shape a b T : trailRuns [sixGap P] (lin3xt2_walk.leanRearG P x G K a b T)=trailRuns leadU (runsA K (Some g) (runsA P a (runsB P b T))).
Proof. reflexivity. Qed.
Theorem read_leadF mg q s : rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+3*P+12<=limit P -> lin3xt2_read.arrives P mg q s ->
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
     destruct (lin3xe3_bottom.mark_any (mg+1) (p4 C) 1 q 3 s (sixGap P) R H1 ltac:(clear - C C0 FL Gg KP Mono Y1 gg w;lia) Y1 Q64 ltac:(clear - C C0 Gg KP S1 gg w;lia) ltac:(clear - C S1 w;lia)) as (a & E & V).
     unfold sixGap in V. rewrite lin3e111_int.six_res in V. exists a. exact (conj E V).
   - pose proof (lift_any mg (p4 P) C KV 1 (S q) 3 s R0 (p4_nonneg P) ltac:(unfold C,Pnx in Q|-*;lia) H) as H1.
     destruct (lin3v13_slot.rejoin_any (mg+1) (p4 C) 1 (S q) s (sixGap P) R Y1 ltac:(clear - C C1 FL Gg KP Mono Y1 gg w;lia) ltac:(clear - Q64;lia) H1 ltac:(clear - C C1 Gg KP S1 gg w;lia) ltac:(clear - C KP S1 Y1 w;lia)) as (a & E & V).
     unfold sixGap in V. rewrite lin3e111_int.six_res in V. exists a. exact (conj E V). }
 destruct Mk as (a & E0 & H0).
 destruct (lin3exi_bottom.marks (mg+1) (p4 C) 1 w tailGs R Y1 ltac:(clear - C FL Gg KP Mono Y1 gg w;lia)
   Fl (S q) 2 a ltac:(clear - Q64;lia) ltac:(intros j J;replace (S q+j) with (q+S j) by (clear;lia);apply Cost;(clear - Big J KP Ll;lia)) H0) as (s1 & E1 & H1).
 rewrite Ll,Lr in H1.
 destruct (scale_six (mg+1) C KE 1 K R ltac:(unfold C,Pnx;(clear - Big KP;lia)) ltac:(discriminate) ltac:(unfold C,Pnx;(clear - Big KP;lia)) (S q+(P-K+1)) s1 ltac:(clear - KP Q64;lia) ltac:(clear - Big C KP LC Lim;lia) H1) as (s2 & E2 & H2).
 replace (S q+(P-K+1)+K) with (q+(P+2)) in H2 by lia. pose proof (Cost (P+2) ltac:(clear - Big KP;lia)) as C2.
 destruct (bank_end (mg+1) (p4 C) KE 1 (q+(P+2)) s2 gg KV 1 (3+(q+(P+2))) R ltac:(clear - C C2 FL Gg KP Mono Y1 gg w;lia) Y1 ltac:(clear - Big KP Q64;lia) ltac:(discriminate) H2 ltac:(clear - C C2 Gg KP gg w;lia) ltac:(clear - C Gg gg w;lia) eq_refl) as (s3 & E3 & H3).
 rewrite Rg in H3. replace (3+(q+(P+2))) with (q+P+5) in H3 by lia.
 exists s3. split;[|exact H3]. unfold lin3exi_bottom.leadU. fold tailGs. cbn [vobj app vtrain]. rewrite E0,vtrain_app,E1,E2. exact E3.
Qed.
Theorem read_leanF mg a b q s : rOK mg -> rOK (mg+1) -> lin3xv4_read.slotRead P G a b -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+4*P+12<=limit P -> lin3xt2_read.arrives P mg q s ->
 exists obj len e,StepM s obj len e /\ stateG (mg+1) (Pnx P) (lin3xv4_read.frontL b,3) (q+lin3xv4_read.growL P a b) e /\
  forall T,den (trailRuns [sixGap P] (lin3xt2_walk.leanRearG P x G K a b T)) 0inf=obj (den T 0inf).
Proof.
 intros R0 R1 W Q Lim H. destruct (read_leadF mg q s R0 R1 Q ltac:(lia) H) as (e & O & M).
 destruct a as [y|];cbn [lin3xv4_read.slotRead lin3xv4_read.growL] in *.
 - destruct W as (Rg & Yr & Wb). rewrite Rg in M.
   destruct (lin3xv4_read.read_fee P K G Big KP mg y q e R1 Yr Q ltac:(lia) M) as (f0 & O2 & M2).
   destruct (lin3xv4_read.word_end P K G Big KP mg b (rN y) (q+2*P+7) f0 R1 Wb ltac:(lia) ltac:(lia) M2) as (o3 & l3 & e3 & Run & At & Dn).
   do 2 eexists. exists e3. split;[exact (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ O) (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ O2) Run))|].
   split;[unfold lin3xv4_read.growL;replace (q+(2*P+7+match b with None => 0 | Some _ => 2*P+4 end)) with (q+2*P+7+match b with None => 0 | Some _ => 2*P+4 end) by lia;exact At|].
   intro T. rewrite shape,(view_unit leadU K g _ ltac:(lia)).
   change (runsA P (Some y) (runsB P b T)) with (trailRuns [] (runsA P (Some y) (runsB P b T))).
   rewrite (view_unit [] P y _ ltac:(lia)),Dn. reflexivity.
 - destruct (lin3xv4_read.word_end P K G Big KP mg b (rN G) (q+P+5) e R1 W ltac:(lia) ltac:(lia) M) as (o3 & l3 & e3 & Run & At & Dn).
   do 2 eexists. exists e3. split;[exact (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ O) Run)|].
   split;[unfold lin3xv4_read.growL;replace (q+(P+5+match b with None => 0 | Some _ => 2*P+4 end)) with (q+P+5+match b with None => 0 | Some _ => 2*P+4 end) by lia;exact At|].
   intro T. rewrite shape,(view_unit leadU K g _ ltac:(lia)). cbn [runsA]. rewrite Dn. reflexivity.
Qed.
(* in the form the row laws ask (lin3xx7_law.slotRead) *)
Theorem slot_leanF mg a b : rOK mg -> rOK (mg+1) -> lin3xv4_read.slotRead P G a b ->
 lin3xx7_law.slotRead P mg (lin3xv4_read.frontL b) (fun T=>trailRuns [sixGap P] (lin3xt2_walk.leanRearG P x G K a b T)).
Proof.
 intros R0 R1 W. exists (lin3xv4_read.growL P a b). split;[unfold lin3xv4_read.growL;destruct a,b;lia|]. split;[unfold lin3xv4_read.growL;destruct a,b;lia|].
 intros y s Y Lim Fr. exact (read_leanF mg a b y s R0 R1 W Y ltac:(lia) Fr).
Qed.
End Read.
End lin3xz4_read.
