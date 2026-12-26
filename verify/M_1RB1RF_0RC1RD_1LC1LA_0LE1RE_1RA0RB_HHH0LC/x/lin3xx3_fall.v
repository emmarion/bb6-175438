(* lin3xx3_fall (lin3xx3, 2026-12-25): lin3xv9_fall with any floor f (lin3xx3_fit.floorOK): fall_law, fall_walk after P - f drops (there: P/2), lean_law, lean_walk for toll - x >= 8 L_f (there: 8 L_(P/2)).
   Made by work/lin3xx3/gen2.py; only the bound changed. *)
From L3 Require lin3e17_law lin3k_phi lin3e24_law lin3e108_l1 lin3e108_end lin3e716_rear lin3e766_lean lin3e695_drop lin3e695_base lin3exi_walk lin3xv9_read lin3xv9_deep lin3xv9_walk lin3xv9_high lin3exi_bottom lin3exi_root lin3xe3_bottom lin3xe3_num lin3e111_int lin3i24_root lin3e722_place lin3e722_price lin3e723_train lin3xs6_z_e734_frozen lin3e42_fast.
From L3 Require lin3ya8_z_xt2_prod lin3xs6_z_e714_reserve lin3xs6_z_f10_guard lin3xs6_z_e727_six lin3xs6_z_h97_link lin3xs6_z_v13_scan lin3xs6_z_i42_link lin3ya8_z_xu3_core lin3ya8_z_xu3_back lin3xu3_core.
From L3 Require lin3xt2_prod lin3xt2_site lin3xt2_read lin3xf1_root lin3x05_guard lin3x05_slot lin3x05_one lin3xe3_root lin3xu2_root lin3xu2_enter lin3xu9_visit lin3xu9_cast lin3xu9_res lin3xu3_back lin3xv7_num lin3xv7_read lin3v13_scan lin3v13_link lin3xs4_parts lin3w23_marker lin3e83_law lin3e727_six lin3i09_trail lin3h97_link lin3i03_meter lin3e716_iter lin3e720_land lin3e786_switch lin3e504_hist lin3e669_origin lin3e669_align lin3exk_root lin3exk_contact lin3xd0_row lin3xt9_core.
From L3 Require lin3xx3_fit lin3xx3_read lin3xx3_deep lin3xv9_fall.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone lin3e35_kap lin3e41_tow lin3e221_loop lin3e223_place lin3e227_upper lin3e525_tick lin3e573_order lin3e659_bound lin3e671_law lin3e699_guard lin3e714_train.
From L3 Require Import lin3b1_jump lin3e35_hcr lin3e9_inv lin3e573_order lin3e668_law lin3e259_index lin3e257_measured lin3e227_upper lin3xv7_num.
From L3 Require Import lin3e774_residue lin3e775_walk lin3xu2_core lin3xu2_row lin3xu2_seed.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lastTurn valueAt wideMarker lin3e93_sweep.p4 lin3e111_marg.BQ lin3e720_land.slots tollL AP KR lin3e786_switch.secondOut lin3e735_fee.middleFee lin3e288_reserve.save shortCost shortToken LpN lin3e504_hist.due.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation contact := lin3x05_guard.contact.
Local Notation slots := lin3e720_land.slots.
Local Notation low k := (lin3e257_measured.lowD k 3).
Local Notation seed k := (lin3e504_hist.due k 0).
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation p4 := lin3e93_sweep.p4.
Local Notation rN := lin3e105_skel.rN.
Local Notation bnE := lin3v07_zero.bnE.
Local Opaque upperP.
Local Notation sixGap := lin3e525_tick.sixGap.
Local Notation fitF := lin3xx3_fit.fitF.
Local Notation exitF := lin3xv9_fall.exitF.
Local Notation growF := lin3xv9_fall.growF.
Local Notation odd_cases := lin3xv9_fall.odd_cases.
Local Notation root_slot := lin3xv9_fall.root_slot.
Local Notation mod4_two := lin3xv9_fall.mod4_two.
Local Notation endRes := lin3exi_bottom.endRes.
Theorem two_tape k f K n g0 gs r0 y s : let P:=upperP k in lin3xx3_fit.floorOK P f -> 7<=k -> rootDate k mod 2=1 -> Forall (fitF P f) (g0::gs) -> (forall b,endRes b (g0::gs)=2) -> 1<=K<=2*P -> f+1<=n<=P -> length (g0::gs)+K+n=2*P+2 ->
 fitF P f r0 /\ rN r0=2 -> Pnx P+36<=y -> y+4*P+13<=limit P -> lin3ya8_z_xu3_core.frontX 1 9 P y s ->
 exists o l e,lin3i03_meter.StepM s o l e /\ lin3xs6_z_i42_link.stateG 10 (Pnx P) (exitF k,3) (y+growF k) e /\
  forall X,den (let '(_,_,a,b):=slots k (rootDate k) in trailRuns (g0::gs) (runsA K (Some r0) (runsA n a (runsB P b X)))) 0inf=o (den X 0inf).
Proof.
 intros P Fo K7 Odd Fit Last Kb Nb Sum R0 Y Lim Fr. pose proof (root_date k K7) as Dt. pose proof (lin3x05_one.root_large k K7) as L12.
 destruct (lin3xv7_root.root_nums k K7 Odd) as (Rg & Ch & M4 & _). fold P in Rg,Ch,M4. pose proof (proj1 Rg) as Big. pose proof (lin3e38_sz.A_big P Rg) as Bg. change (4^Z.of_nat P)%Z with (scale P) in Bg.
 pose proof (lin3xx3_fit.floor_le P f Fo) as Hf. rewrite (lin3xv7_root.p4_scale P) in Hf.
 assert (Ar:lin3xv9_read.arrives 9 P y s) by exact Fr.
 assert (Rk:lin3xs6_z_f10_guard.rOK 9 /\ lin3xs6_z_f10_guard.rOK (9+1)) by (unfold lin3xs6_z_f10_guard.rOK;lia).
 unfold exitF,growF. fold P. destruct (odd_cases _ Odd) as [M|M];rewrite M;cbn [Nat.eqb].
 - destruct (lin3xu3_back.root_fee k K7 Odd M) as (g & S1 & ((Fl & Fu) & Fr3)). fold P in Fl,Fu. rewrite S1.
   assert (Fe:fitF P f g) by (unfold lin3xx3_fit.fitF;split;[nia|exact Fu]).
   destruct (lin3xx3_read.read_two P f K n g0 gs r0 g Fo Fit Last Kb Nb Sum R0 Fe 9 y s (proj1 Rk) (proj2 Rk) ltac:(lia) Lim Ar) as (o & l & e & Run & Mg & D).
   exists o,l,e. split;[exact Run|]. split;[rewrite Fr3 in Mg;replace (y+(2*P+7)) with (y+2*P+7) by lia;exact Mg|]. intro X. exact (D _).
 - destruct (lin3i24_root.third_facts k (rootDate k) K7 Dt L12 M) as (L & Pr). pose proof (lin3i24_root.third_slots k (rootDate k) ltac:(lia) L12 M) as S3. cbv zeta in S3. fold P in S3,Pr,L.
   match type of S3 with _=(_,_,Some ?a,Some ?b) => set (g:=a) in *;set (gf:=b) in * end. rewrite S3.
   destruct Pr as (((Ya & Yb) & Yr) & Pb & _ & Rb).
   assert (N0:(0<=p4 (Pnx P))%Z) by exact (lin3f27_link.p4_nonneg _).
   assert (Fe:fitF P f g) by (unfold lin3xx3_fit.fitF;rewrite (lin3xv7_root.p4_scale P) in Ya;lia).
   destruct (lin3xx3_read.read_two P f K n g0 gs r0 g Fo Fit Last Kb Nb Sum R0 Fe 9 y s (proj1 Rk) (proj2 Rk) ltac:(lia) Lim Ar) as (o & l & e & Run & Mg & D).
   change (rN g) with (lin3e105_skel.rN g) in Mg. rewrite Yr in Mg.
   pose proof (lin3f27_link.limit_mono P (2*P+1) ltac:(lia)) as L2.
   assert (WE:lin3e723_train.wideEnough P (y+2*P+7)) by (unfold lin3e723_train.wideEnough;lia).
   destruct (lin3xs6_z_e734_frozen.variable_B (9+1) P (y+2*P+7) e gf ltac:(lia) Ch WE Pb Mg) as (fe & Xo & F). rewrite Rb in F.
   do 2 eexists. exists fe. split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ Run (lin3i03_meter.vobjXM_ok _ _ _ Xo))|]. split.
   + unfold lin3xs6_z_i42_link.stateG. cbn [fst snd]. replace (y+(4*P+11)) with (y+2*P+7+PEof P) by (unfold PEof;lia). exact F.
   + intro X. rewrite D,lin3h97_link.frozen_view. reflexivity.
Qed.
(* ---- 512 X < 15 A : after P/2 drops ---- *)
Definition fallB k f (X:list run) : list run := let P:=upperP k in let '(_,_,a,b):=slots k (rootDate k) in
 match a with Some g => leanBack P (P-f-1) (contact k) g (runsB P b X) | None => [] end.
Definition fallAt k f : Prop := (AP (upperP k)<contact k<tollL (upperP k) /\ contact k<=9*scale (upperP k) /\ 512*scale (upperP k)<15*lin3e772_index.chargeAt (upperP k) (contact k))%Z /\ lin3xx3_deep.deepFall (upperP k) f (contact k).
Theorem fall_numbers k f : let P:=upperP k in lin3xx3_fit.floorOK P f -> 7<=k -> rootDate k mod 2=1 -> k+5+(P-f)<P -> fallAt k f ->
 let '(ws,(q,n,T,v)):=cascadeH P (P-f-1) (contact k) in
 length (sixLabel P::ws)=P-f /\ f+1<=n<=P /\ q+n=P+f /\ Forall (fun m=>scale f+2<=m<=64*(scale P*scale P))%Z (ws++[v]) /\
 (scale f<= -T-8*Z.of_N (LpN q)-6<=64*(scale P*scale P))%Z /\ ((-T-8*Z.of_N (LpN q)-6) mod 4=2)%Z /\ fellAll q T.
Proof.
 intros P Fo K Odd J ((Pr & Hx & Hi) & Deep). fold P in Pr,Hx,Hi,Deep. destruct (lin3xv7_root.root_nums k K Odd) as (Rg & _ & M4 & _ & X0). fold P in Rg,M4.
 pose proof (lin3xv9_high.past_slot k K Odd Pr Hx) as Ps. destruct (lin3xv9_high.high_slot k K Odd Ps) as (a & b & G & Sl). fold P in Sl.
 pose proof (lin3xe3_root.root_residue k (rootDate k) K (root_date k K) Odd) as Res. pose proof (lin3xu2_enter.windowed_root k (contact k) ltac:(lia) Res) as W. change (lin3e38_lvl.PL k 1) with P in W.
 exact (lin3xx3_deep.deep_numbers P f (k+5) (contact k) a b G Fo Rg M4 ltac:(lia) J (lin3xu9_cast.fam_windowed P (k+5) _ W) Sl Hi (conj X0 Hx) Deep).
Qed.
Definition fallR k f fr : lin3xt2_prod.rootG := lin3xt2_prod.mkG (S (rootDate k)) (mk2 (rootDate k)) (fallB k f) fr.
Theorem fall_law n0 f fr : let k:=level (S n0) in lin3xx3_fit.floorOK (upperP k) f -> 7<=k -> rootDate k mod 2=1 -> k+5+(upperP k-f)<upperP k -> fallAt k f -> lin3ya8_z_xt2_prod.RootLawG n0 (rootDate k) (fallR k f fr).
Proof.
 intros k Fo K Odd J Fa. pose proof (fall_numbers k f Fo K Odd J Fa) as Nm. pose proof Fo as (_ & Fl1 & Fl2 & _). assert (Fl3:2*f<=upperP k) by (pose proof (Nat.div_mod_eq (upperP k) 2);lia). pose proof Fa as ((Pr & Hx & Hi) & _). destruct (lin3xv7_root.root_nums k K Odd) as (Rg & _). pose proof (proj1 Rg) as Big.
 apply (lin3xv9_walk.law_over n0 (fallB k f) fr K Odd). intros U c At. fold k.
 replace (fallB k f (lin3e786_switch.secondOut k (rootDate k) U)) with (lin3xu2_root.bottomOf (fun P=>leanBack P (upperP k-f-1)) k U)
  by (unfold lin3xu2_root.bottomOf,fallB;cbv zeta;destruct (slots k (rootDate k)) as [[[m G] a] b];reflexivity).
 apply (lin3xu2_root.root_lean (S n0) U c (upperP k-f-1) K Odd).
 - fold k. pose proof (Nat.div_mod_eq (upperP k) 2). pose proof (Nat.mod_upper_bound (upperP k) 2 ltac:(lia)). lia.
 - exact (lin3xv9_high.past_slot k K Odd Pr Hx).
 - exact Hi.
 - fold k. destruct (cascadeH (upperP k) (upperP k-f-1) (contact k)) as [ws [[[q n] T] v]]. exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Nm)))))).
 - exact At.
Qed.
Theorem fall_walk n0 z mm f : let k:=level (S n0) in let P:=upperP k in lin3xx3_fit.floorOK P f -> k=z+7 -> (64<=lin3e83_law.pK k)%Z -> 2*(8*k+64)<=rootDate k -> rootDate k mod 2=1 -> k+5+(P-f)<P -> fallAt k f ->
 lin3xs4_parts.Vis n0 mm -> lin3ya8_z_xt2_prod.WalkG n0 mm (fallR k f (exitF k)).
Proof.
 intros k P Fo Kz P64 BigC Odd J Fa V. assert (K:7<=k) by lia. pose proof (fall_numbers k f Fo K Odd J Fa) as Nm. fold P in Nm. pose proof Fo as (_ & Fl1 & Fl2 & _). assert (Fl3:2*f<=P) by (pose proof (Nat.div_mod_eq P 2);lia). destruct (lin3xv7_root.root_nums k K Odd) as (Rg & _ & M4 & _). fold P in Rg,M4. pose proof (proj1 Rg) as Big. pose proof (Nat.div_mod_eq P 4) as D4.
 pose proof (Nat.div_mod_eq P 2) as D2. pose proof (Nat.mod_upper_bound P 2 ltac:(lia)) as B2.
 apply (lin3xv9_walk.walk_over n0 z mm (fallB k f) (exitF k) (growF k) Kz P64 BigC Odd (proj1 (proj1 Fa)) ltac:(fold k P;unfold growF;fold P;destruct (rootDate k mod 4=?1);lia));[|exact V]. fold k P.
 intros y s Y Lim Fr. destruct (root_slot k K Odd) as (g & b & Sg).
 destruct (cascadeH P (P-f-1) (contact k)) as [ws [[[q n] T] v]] eqn:Ec. destruct Nm as (Len & N & Q & All & Rb & Rm & _).
 assert (Pn:(p4 (Pnx P)=65536*((scale P*scale P)*(scale P*scale P)))%Z) by apply lin3xu3_num.pnx_big.
 pose proof (scale_pos P) as X1. assert (Sq:(scale P<=scale P*scale P /\ scale P*scale P<=(scale P*scale P)*(scale P*scale P))%Z) by (split;nia).
 pose proof (lin3xu9_mark.scale_mono f P ltac:(lia)) as Hf. pose proof (scale_pos f) as H1.
 assert (Hs:p4 f=scale f) by apply lin3xv7_root.p4_scale.
 assert (Ld:Forall (fitF P f) (dropped ((sixLabel P::ws)++[v]) (Z.of_nat (6*lin3k_phi.Lp q+2)))).
 { unfold dropped. apply Forall_app. split.
   - rewrite Forall_map. cbn [app]. constructor.
     + unfold lin3xx3_fit.fitF,sixLabel. pose proof (lin3e17_law.LpN_Z P) as LP. fold (scale (S P)) in LP. rewrite scaleS in LP. lia.
     + eapply Forall_impl;[|exact All]. intros m Hm. cbv beta in Hm. unfold lin3xx3_fit.fitF. lia.
   - constructor;[|constructor]. replace (Z.to_N (Z.of_nat (6*lin3k_phi.Lp q+2)-2)) with (sixGap q) by (rewrite <-lin3xe3_bottom.six_as;lia). exact (lin3xx3_read.six_fit P f q Fo ltac:(lia) ltac:(lia)). }
 assert (Le:forall b0,endRes b0 (dropped ((sixLabel P::ws)++[v]) (Z.of_nat (6*lin3k_phi.Lp q+2)))=2).
 { intro b0. unfold dropped. rewrite lin3exi_bottom.endRes_snoc. replace (Z.to_N (Z.of_nat (6*lin3k_phi.Lp q+2)-2)) with (sixGap q) by (rewrite <-lin3xe3_bottom.six_as;lia). exact (lin3e111_int.six_res q). }
 assert (Ln:length (dropped ((sixLabel P::ws)++[v]) (Z.of_nat (6*lin3k_phi.Lp q+2)))=P-f+2) by (unfold dropped;rewrite length_app,length_map,length_app;cbn [length] in *;lia).
 set (ds:=dropped ((sixLabel P::ws)++[v]) (Z.of_nat (6*lin3k_phi.Lp q+2))) in *. destruct ds as [|g0 gs] eqn:Ed;[cbn [length] in Ln;lia|].
 set (r0:=Z.to_N (-T-8*Z.of_N (LpN q)-6)).
 assert (Rf:fitF P f r0).
 { unfold lin3xx3_fit.fitF,r0. rewrite Hs,Pn. clear - Rb Sq H1 X1. lia. }
 assert (Rz:(0<= -T-8*Z.of_N (LpN q)-6)%Z) by (clear - Rb H1;lia).
 destruct (two_tape k f q n g0 gs r0 y s Fo K Odd Ld Le ltac:(fold P;lia) ltac:(fold P;lia) ltac:(fold P;lia) (conj Rf (mod4_two _ Rz Rm)) Y Lim Fr) as (o & l & e & Run & Mg & D).
 exists o,l,e. split;[exact Run|]. split;[exact Mg|]. intro X. rewrite <-(D X). unfold fallB. cbv zeta. fold P. rewrite Sg. unfold leanBack. rewrite Ec. fold ds. rewrite Ed. reflexivity.
Qed.
(* ---- 8.67 X <= x, toll - x >= 8 L_(P/2) : no drop ---- *)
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
 assert (Sq:(scale P<=scale P*scale P /\ scale P*scale P<=(scale P*scale P)*(scale P*scale P))%Z) by (split;nia).
 unfold lin3exi_bottom.leadU,lin3e108_l1.leanGs. split;[|split].
 - constructor;[exact (lin3xx3_read.six_fit P f P Fo ltac:(lia) (le_n _))|]. apply Forall_app. split.
   + rewrite Forall_map. apply Forall_rev. unfold lin3e24_law.frB. rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I.
     replace (N.of_nat (6*lin3k_phi.Lp (K+i)+2)-2)%N with (sixGap (K+i)) by (rewrite <-lin3xe3_bottom.six_as;lia). exact (lin3xx3_read.six_fit P f (K+i) Fo ltac:(lia) ltac:(lia)).
   + constructor;[unfold lin3xx3_fit.fitF;rewrite (lin3xv7_root.p4_scale f);lia|]. constructor;[|constructor]. rewrite lin3xe3_bottom.six_as. exact (lin3xx3_read.six_fit P f K Fo ltac:(lia) ltac:(lia)).
 - cbn [length]. rewrite length_app,length_map,length_rev. unfold lin3e24_law.frB. rewrite length_map,length_seq. cbn [length]. lia.
 - intro b. cbn [lin3exi_bottom.endRes]. rewrite (app_assoc _ [_] [_]:_ ++ [(Z.to_N (3*D+14)-2)%N;N.of_nat (6*lin3k_phi.Lp K)]=_). rewrite lin3exi_bottom.endRes_snoc,lin3xe3_bottom.six_as. exact (lin3e111_int.six_res K).
Qed.
Lemma lead_rest : fitF P f (Z.to_N (Z.of_N (sixGap P)-4*D-12)) /\ rN (Z.to_N (Z.of_N (sixGap P)-4*D-12))=2.
Proof.
 destruct lead_nums as ((A & B & C & L & G) & Kh).
 assert (Pn:(p4 (Pnx P)=65536*((scale P*scale P)*(scale P*scale P)))%Z) by apply lin3xu3_num.pnx_big.
 assert (Sq:(scale P<=scale P*scale P /\ scale P*scale P<=(scale P*scale P)*(scale P*scale P))%Z) by (split;nia).
 pose proof (lin3xe3_num.six_val P) as S6. split.
 - unfold lin3xx3_fit.fitF. rewrite (lin3xv7_root.p4_scale f). lia.
 - unfold lin3e105_skel.rN. apply Nat2Z.inj. rewrite N_nat_Z,N2Z.inj_mod,Z2N.id by lia. change (Z.of_N 4) with 4%Z.
   pose proof (lin3e111_int.six_res P) as R. unfold lin3e105_skel.rN in R. apply (f_equal Z.of_nat) in R.
   rewrite N_nat_Z,N2Z.inj_mod in R. change (Z.of_N 4) with 4%Z in R. fold (sixGap P) in R.
   replace (Z.of_N (sixGap P)-4*D-12)%Z with (Z.of_N (sixGap P)+(-D-3)*4)%Z by ring. rewrite Z_mod_plus_full. exact R.
Qed.
End Lead.
Lemma lean_nums k f : 7<=k -> rootDate k mod 2=1 -> leanAt k f -> let P:=upperP k in let K:=lin3e716_rear.fall (low k) (contact k) in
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
Theorem lean_law n0 f fr : let k:=level (S n0) in 7<=k -> rootDate k mod 2=1 -> leanAt k f -> lin3ya8_z_xt2_prod.RootLawG n0 (rootDate k) (leanR k fr).
Proof.
 intros k K Odd La. destruct (lean_nums k f K Odd La) as (Rm & _).
 apply (lin3xv9_walk.law_over n0 (leanB_ k) fr K Odd). intros U c At. exact (lin3exi_root.root_leanU (S n0) U c K Odd Rm At).
Qed.
Theorem lean_walk n0 z mm f : let k:=level (S n0) in lin3xx3_fit.floorOK (upperP k) f -> k=z+7 -> (64<=lin3e83_law.pK k)%Z -> 2*(8*k+64)<=rootDate k -> rootDate k mod 2=1 -> leanAt k f ->
 lin3xs4_parts.Vis n0 mm -> lin3ya8_z_xt2_prod.WalkG n0 mm (leanR k (exitF k)).
Proof.
 intros k Fo Kz P64 BigC Odd La V. assert (K:7<=k) by lia. destruct (lean_nums k f K Odd La) as (_ & Cap & Kb & Dk). set (P:=upperP k) in *. set (j:=lin3e716_rear.fall (low k) (contact k)) in *.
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
