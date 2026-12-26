(* lin3yb1_mread (stage lin3yb1): READING THE TAPE A MISSED CONTACT LEAVES UNDER THE ROOT ROW, the price x and the slot (gap G, fee a, word b) as variables.
   readAt P B f g : from the row's exit the register walks B and leaves front (f,3), at most g deeper.
   read_high (strips, x <= 9 X), read_fall (15 A > 512 X), read_lean (867 X <= 100 x, x + 8 L_f <= toll) for oddSlot; read_even for evenSlot.
   Copied from lin3xx3_high, lin3xx3_fall, lin3xx4_walk by work/lin3yb1/gen_read.py (there x = contact k and the slot is lin3e720_land.slots k (rootDate k)); register only, no route, no level, no step bound. *)
From L3 Require lin3s7_blk lin3xv7_root lin3xv7_three lin3xv9_walk lin3e695_drop lin3e695_band lin3e695_base.
From L3 Require lin3ya8_z_xt2_prod lin3xs6_z_e714_reserve lin3xs6_z_f10_guard lin3xs6_z_e727_six lin3xs6_z_h97_link lin3xs6_z_v13_scan lin3xs6_z_i42_link lin3ya8_z_xu3_core lin3ya8_z_xu3_back lin3xu3_core.
From L3 Require lin3xt2_prod lin3xt2_site lin3xt2_read lin3xf1_root lin3x05_guard lin3x05_slot lin3x05_one lin3xe3_root lin3xu2_root lin3xu2_enter lin3xu9_visit lin3xu9_cast lin3xu9_res lin3xu3_back lin3xv7_num lin3xv7_read lin3v13_scan lin3v13_link lin3xs4_parts lin3w23_marker lin3e83_law lin3e727_six lin3i09_trail lin3h97_link lin3i03_meter lin3e716_iter lin3e720_land lin3e786_switch lin3e504_hist lin3e669_origin lin3e669_align lin3exk_root lin3exk_contact lin3xd0_row lin3xt9_core.
From L3 Require lin3xx3_fit lin3xv9_high lin3xv9_three.
From L3 Require lin3xv7_three lin3xu3_coll lin3e38_lvk lin3e724_tok lin3e722_place lin3e722_price lin3i24_root lin3xd0_room lin3e271_full lin3e42_fast lin3f23_bottom lin3e723_intro lin3e229_hit.
From L3 Require lin3e17_law lin3k_phi lin3e24_law lin3e108_l1 lin3e108_end lin3e716_rear lin3e766_lean lin3e695_drop lin3e695_base lin3exi_walk lin3xv9_read lin3xv9_deep lin3xv9_walk lin3xv9_high lin3exi_bottom lin3exi_root lin3xe3_bottom lin3xe3_num lin3e111_int lin3i24_root lin3e722_place lin3e722_price lin3e723_train lin3xs6_z_e734_frozen lin3e42_fast.
From L3 Require lin3xx3_fit lin3xx3_read lin3xx3_deep lin3xv9_fall.
From L3 Require lin3yb1_mslot lin3yb1_mway lin3xx3_fall lin3xx4_read lin3ya8_z_xt2_read lin3xt2_read lin3xt2_walk.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone lin3e35_kap lin3e41_tow lin3e221_loop lin3e223_place lin3e227_upper lin3e525_tick lin3e573_order lin3e659_bound lin3e671_law lin3e699_guard lin3e714_train.
From L3 Require Import lin3b1_jump lin3e35_hcr lin3e9_inv lin3e573_order lin3e668_law lin3e259_index lin3e257_measured lin3e227_upper lin3xv7_num.
From L3 Require Import lin3e774_residue lin3e775_walk lin3xu2_core lin3xu2_row lin3xu2_seed.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Opaque rootDate lastTurn valueAt wideMarker lin3e93_sweep.p4 lin3e111_marg.BQ lin3e720_land.slots tollL AP KR lin3e786_switch.secondOut lin3e735_fee.middleFee lin3e288_reserve.save shortCost shortToken LpN lin3e504_hist.due.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation rN := lin3e105_skel.rN.
Local Notation bnE := lin3v07_zero.bnE.
Local Opaque upperP.
Local Notation sixGap := lin3e525_tick.sixGap.
Local Notation fitF := lin3xx3_fit.fitF.
Local Notation mod4_two := lin3xv9_fall.mod4_two.
Local Notation endRes := lin3exi_bottom.endRes.
Local Notation oddSlot := lin3yb1_mslot.oddSlot.
Local Notation evenSlot := lin3yb1_mslot.evenSlot.
Local Notation backB := lin3yb1_mway.backB.
Definition readAt (P:nat) (B:list run->list run) (f:lin3f27_link.front) (gr:nat) : Prop := forall y s,Pnx P+36<=y -> y+4*P+13<=limit P -> lin3ya8_z_xu3_core.frontX 1 9 P y s ->
 exists o l e,lin3i03_meter.StepM s o l e /\ lin3xs6_z_i42_link.stateG 10 (Pnx P) (f,3) (y+gr) e /\ forall X,den (B X) 0inf=o (den X 0inf).
Section Odd.
Variables (k f:nat) (x:Z) (a b:option N).
Local Notation P := (upperP k).
Hypothesis K : 7<=k.
Hypothesis Rg : lin3e38_sz.RegSz P.
Hypothesis Ch : lin3e39_sz.ChSz P.
Hypothesis M4 : P mod 4=0.
Hypothesis X3 : (x mod 4=3)%Z.
Hypothesis X0 : (0<=x)%Z.
Hypothesis Res : (x mod lin3e9_inv.mZ (k+5)=lin3e38_k2.c2K k)%Z.
Hypothesis Fo : lin3xx3_fit.floorOK P f.
Hypothesis Sa : oddSlot P a b.
Definition highF : lin3f27_link.front := match b with None => F1 | Some _ => FV end.
Definition highG : nat := match b with None => 2*P+7 | Some _ => 4*P+13 end.
Definition exitF : lin3f27_link.front := match b with None => FV | Some _ => F1 end.
Definition growF : nat := match b with None => 2*P+7 | Some _ => 4*P+11 end.
Lemma fam_x : lin3xu9_cast.fam lin3e774_land.good P (k+5) x.
Proof. pose proof (lin3xu2_enter.windowed_root k x ltac:(lia) Res) as W. change (lin3e38_lvl.PL k 1) with P in W. exact (lin3xu9_cast.fam_windowed P (k+5) x W). Qed.
Section Strip.
Variable i : nat.
Hypothesis Sl : exists a b G,highSlot P x a b G.
Hypothesis J : k+5+S i<P.
Hypothesis J2 : S i+f<=P.
Hypothesis On : onStrip P (S i) x.
Theorem high_facts :
 let '(ws,(q,n,T,v)):=cascadeH P i x in
 length (sixLabel P::ws)=S i /\ 1<=n<=P /\ q=P-S i+(P-n) /\ Forall (lin3xx3_fit.fitF P f) (List.map (fun m=>Z.to_N (m-2)) (List.app (sixLabel P::ws) [v])) /\
 lin3xx3_fit.fitF P f (Z.to_N (shortToken q n T-2)) /\ rN (Z.to_N (shortToken q n T-2))=0 /\
 (0<=shortCost (P+(P-n)) n T<=274*(scale P*scale P))%Z /\ (shortCost (P+(P-n)) n T mod 4=0)%Z /\
 (n,T)=fst (lin3e775_law.priceSeek P (lowered P (S i) x)) /\ lin3xu3_num.stopAt P n T.
Proof.
 destruct Sl as (a0 & b0 & G & Sl0).
 pose proof (lin3e38_sz.KR_R P Rg) as KE. pose proof (lin3e38_sz.AP_R P Rg) as AE. pose proof (lin3e38_sz.L_A P Rg) as LA. pose proof (lin3e38_sz.n_A P Rg) as NA. pose proof (lin3e38_sz.A_big P Rg) as Bg.
 change (4^Z.of_nat P)%Z with (scale P) in *.
 pose proof (lin3xx3_fit.floor_le P f Fo) as Hf. rewrite (lin3xv7_root.p4_scale P) in Hf.
 assert (Pn:(p4 (Pnx P)=65536*((scale P*scale P)*(scale P*scale P)))%Z) by apply lin3xu3_num.pnx_big.
 assert (Sq:(1000*scale P<=scale P*scale P /\ scale P*scale P<=(scale P*scale P)*(scale P*scale P))%Z) by (split;nia).
 assert (Lo:(p4 f+2<=6*Z.of_N (LpN (P-S i))+2)%Z).
 { pose proof (lin3e35_hcr.pow4_L (P-S i)) as E. rewrite <-lin3e93_sweep.p4_eq,lin3e105_skel.p4S' in E.
   pose proof (lin3x11_debris.p4_mono f (P-S i) ltac:(lia)) as M2.
   pose proof (lin3f27_link.p4_nonneg (P-S i)). pose proof (lin3e35_kap.LpN_lin (P-S i)). lia. }
 assert (Hx:(15*(4*x)<=512*scale P)%Z).
 { pose proof (proj1 (strip_edges P (S i) x ltac:(lia)) On) as [_ E]. pose proof (scale_pos (S i)) as Y0. unfold lin3e772_index.chargeAt in E.
   destruct (Z_le_gt_dec (15*(4*x)) (512*scale P)) as [G0|G0];[exact G0|exfalso].
   assert (E2:(512*scale P*scale (S i)<=15*(12*Z.of_nat P+16+4*x)*scale (S i))%Z) by (apply Z.mul_le_mono_nonneg_r;lia).
   replace ((512*scale (S i)-40)*scale P)%Z with (512*scale P*scale (S i)-40*scale P)%Z in E by ring. pose proof (scale_pos P). lia. }
 pose proof (lin3xu9_visit.high_visit _ lin3xu9_res.res_good P (k+5) x a0 b0 G i (p4 f+2)%Z (64*p4 (Pnx P))%Z ltac:(lia) J fam_x Sl0 On Lo
   ltac:(lia) ltac:(lia)) as Vis.
 destruct (cascadeH P i x) as [ws [[[q n] T] v]]. destruct Vis as (Fl & _ & (Nl & _ & _ & All)). pose proof Fl as (Len & _ & _ & N & Q & _).
 destruct (lin3xv7_num.lowered_band P (S i) x ltac:(lia) X3 On) as (_ & LoY & _).
 assert (Y0:(0<=lowered P (S i) x)%Z) by (unfold lin3e772_index.chargeAt in LoY;lia).
 destruct (lin3xv7_num.rung_token P (S i) x n T _ q v Rg Ch M4 ltac:(lia) Y0 X3 On Fl Nl) as ((R0 & Tk) & Cb & C4).
 split;[exact Len|]. split;[exact N|]. split;[lia|]. split;[|split;[|split;[exact R0|split;[exact Cb|split;[exact C4|split;[exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Fl))))))|]]]]]].
 - rewrite Forall_map. cbn [List.app]. constructor.
   + unfold lin3xx3_fit.fitF. pose proof (lin3f27_link.p4_nonneg f). unfold sixLabel. lia.
   + eapply Forall_impl;[|exact All]. intros m Hm. unfold lin3xx3_fit.fitF. cbv beta in Hm. rewrite Z2N.id by (pose proof (lin3f27_link.p4_nonneg f);lia). lia.
 - unfold lin3xx3_fit.fitF. rewrite (lin3xv7_root.p4_scale P) in Tk. lia.
 - exact (lin3xv7_num.lowered_stop P (S i) x n T _ q v ltac:(lia) ltac:(lia) X3 On Fl Nl).
Qed.
Theorem high_read x0 mg g r y s : x0<=1 ->
 (let '(_,(q,n,T,_)):=cascadeH P i x in lin3xv7_num.roomAt P (2*P+2-S i) (lin3xv7_num.restRung g q n T) r) ->
 lin3xs6_z_f10_guard.rOK mg -> lin3xs6_z_f10_guard.rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+4*P+13<=limit P -> lin3ya8_z_xu3_core.frontX x0 mg P y s ->
 exists o l e,lin3xu3_core.StepX x0 s o l e /\ lin3xs6_z_e714_reserve.margin (mg+1) (p4 (Pnx P)) lin3e93_sweep.K1 (1-x0) (y+2*P+6+x0) r e /\
  forall R,den (highBack P i x g R) 0inf=o (den R 0inf).
Proof.
 intros X01 Rm R0 R1 Y Lim Fr. pose proof high_facts as Fa. pose proof (proj1 Rg) as Big.
 unfold highBack. destruct (cascadeH P i x) as [ws [[[q n] T] v]]. destruct Fa as (Len & N & Q & All & Tk & T0 & Cb & C4 & _).
 unfold dropped,shortTape. assert (Lm:length (List.map (fun m=>Z.to_N (m-2)) (List.app (sixLabel P::ws) [v]))=S (S i)) by (rewrite length_map,length_app;cbn [length] in *;lia).
 destruct (List.map (fun m=>Z.to_N (m-2)) (List.app (sixLabel P::ws) [v])) as [|m0 ms] eqn:Em;[discriminate|].
 replace (q+n+3) with (S (2*P+2-S i)) by lia.
 exact (lin3xx3_fit.read_drops x0 mg P f m0 ms (2*P+2-S i) _ _ r y s X01 Fo R0 R1 All Tk T0 ltac:(lia) ltac:(rewrite Lm;lia) Rm Y Lim Fr).
Qed.
Theorem read_high : readAt P (backB (fun p=>highBack p i) P x a b) highF highG /\ 1<=highG<=4*P+13.
Proof.
 split;[|unfold highG;destruct b;lia]. intros y s Y Lim Fr. pose proof high_facts as Fa. destruct Sa as [(g & Ea & Eb & ((Fl & Fu) & Fr3) & _)|(v1 & v2 & gf & Ea & Eb & Yb & Zb & (_ & Pb & _ & Rb) & _)];unfold highF,highG;rewrite Ea,Eb.
 - assert (Rm:let '(_,(q,n,T,_)):=cascadeH P i x in lin3xv7_num.roomAt P (2*P+2-S i) (lin3xv7_num.restRung g q n T) 3).
   { destruct (cascadeH P i x) as [ws [[[q n] T] v]]. destruct Fa as (_ & N & Q & _ & _ & _ & Cb & C4 & _). subst q.
     exact (lin3xv7_num.rung_rest P (S i) n T g 3 ltac:(lia) ltac:(lia) N ltac:(lia) Fu (proj1 Cb) (lin3xu3_num.rest_ok P g _ Rg Ch M4 Fl Fu Fr3 Cb C4)). }
   destruct (high_read 1 9 g 3 y s ltac:(lia) Rm ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) Y Lim Fr) as (o & l & e & Run & Mg & D).
   exists o,l,e. split;[exact Run|]. split.
   + replace (y+(2*P+7)) with (y+2*P+6+1) by lia. exact Mg.
   + intro X. exact (D _).
 - set (g:=lin3e271_full.train_cost P v1 v2) in *. pose proof (lin3e42_fast.regA_PL k 1 ltac:(lia)) as RA. change (lin3e38_lvl.PL k 1) with P in RA.
   assert (L:128<=P) by (pose proof (proj1 Rg);lia).
   destruct (lin3xv7_num.lowered_band P (S i) x ltac:(lia) X3 On) as (Y3 & LoY & _).
   assert (Fu:(Z.of_N g<=64*p4 (Pnx P))%Z).
   { pose proof (lin3e722_place.good_fee P _ _ RA M4 Yb Zb) as (Fu & _). change (Z.to_N _) with g in Fu. pose proof (lin3f27_link.p4_nonneg (Pnx P)). lia. }
   assert (Rm:let '(_,(q,n,T,_)):=cascadeH P i x in lin3xv7_num.roomAt P (2*P+2-S i) (lin3xv7_num.restRung g q n T) 1).
   { destruct (cascadeH P i x) as [ws [[[q n] T] v]]. destruct Fa as (_ & Nn & Qe & _ & _ & _ & Cb & _ & Sk & St). subst q.
     refine (lin3xv7_num.rung_rest P (S i) n T g 1 ltac:(lia) ltac:(lia) ltac:(exact Nn) ltac:(lia) _ (proj1 Cb) _);[exact Fu|]. exact (lin3xv7_three.three_room P _ _ _ n T RA Ch M4 Yb Zb Y3 ltac:(unfold lin3e772_index.chargeAt in LoY;pose proof (lin3e38_sz.n_A P Rg) as NA;change (4^Z.of_nat P)%Z with (scale P) in NA;pose proof (lin3e38_sz.A_big P Rg) as Bg;change (4^Z.of_nat P)%Z with (scale P) in Bg;lia) LoY (lin3xv9_three.rung_low P i _ ltac:(lia) X3 On) Sk St). }
   destruct (high_read 1 9 g 1 y s ltac:(lia) Rm ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) Y Lim Fr) as (o1 & l1 & e1 & R1 & M1 & D1).
   pose proof (lin3f27_link.limit_mono P (Pnx P) ltac:(unfold Pnx;lia)) as Lm.
   destruct (lin3ya8_z_xu3_core.lone_word (9+1) P 0 (y+2*P+6+1) e1 gf ltac:(lia) ltac:(lia) L M4 Ch ltac:(lia) ltac:(lia) Pb Rb M1) as (e & It & End).
   do 2 eexists. exists e. split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ R1 (lin3xu3_core.itemX 1 _ _ _ It))|]. split.
   + replace (y+(4*P+13)) with (y+2*P+6+1+0+(2*P+3)+3) by lia. exact End.
   + intro X. unfold lin3yb1_mway.backB. rewrite D1,lin3f23_bottom.frozen_rear. reflexivity.
Qed.
End Strip.
Lemma fee_some : exists g,a=Some g.
Proof. destruct Sa as [(g & E & _)|(v1 & v2 & gf & E & _)];eexists;exact E. Qed.
Theorem two_tape Kd n g0 gs r0 y s : Forall (fitF P f) (g0::gs) -> (forall b0,endRes b0 (g0::gs)=2) -> 1<=Kd<=2*P -> f+1<=n<=P -> length (g0::gs)+Kd+n=2*P+2 ->
 fitF P f r0 /\ rN r0=2 -> Pnx P+36<=y -> y+4*P+13<=limit P -> lin3ya8_z_xu3_core.frontX 1 9 P y s ->
 exists o l e,lin3i03_meter.StepM s o l e /\ lin3xs6_z_i42_link.stateG 10 (Pnx P) (exitF,3) (y+growF) e /\
  forall X,den (trailRuns (g0::gs) (runsA Kd (Some r0) (runsA n a (runsB P b X)))) 0inf=o (den X 0inf).
Proof.
 intros Fit Last Kb Nb Sum R0 Y Lim Fr. pose proof (proj1 Rg) as Big. pose proof (lin3e38_sz.A_big P Rg) as Bg. change (4^Z.of_nat P)%Z with (scale P) in Bg.
 pose proof (lin3xx3_fit.floor_le P f Fo) as Hf. rewrite (lin3xv7_root.p4_scale P) in Hf.
 assert (Ar:lin3xv9_read.arrives 9 P y s) by exact Fr.
 assert (Rk:lin3xs6_z_f10_guard.rOK 9 /\ lin3xs6_z_f10_guard.rOK (9+1)) by (unfold lin3xs6_z_f10_guard.rOK;lia).
 destruct Sa as [(g & Ea & Eb & ((Fl & Fu) & Fr3) & _)|(v1 & v2 & gf & Ea & Eb & _ & _ & (((Ya & Yb) & Yr) & Pb & _ & Rb) & _)];unfold exitF,growF;rewrite Ea,Eb.
 - assert (Fe:fitF P f g) by (unfold lin3xx3_fit.fitF;split;[nia|exact Fu]).
   destruct (lin3xx3_read.read_two P f Kd n g0 gs r0 g Fo Fit Last Kb Nb Sum R0 Fe 9 y s (proj1 Rk) (proj2 Rk) ltac:(lia) Lim Ar) as (o & l & e & Run & Mg & D).
   exists o,l,e. split;[exact Run|]. split;[rewrite Fr3 in Mg;replace (y+(2*P+7)) with (y+2*P+7) by lia;exact Mg|]. intro X. exact (D _).
 - set (g:=lin3e271_full.train_cost P v1 v2) in *.
   assert (N0:(0<=p4 (Pnx P))%Z) by exact (lin3f27_link.p4_nonneg _).
   assert (Fe:fitF P f g) by (unfold lin3xx3_fit.fitF;rewrite (lin3xv7_root.p4_scale P) in Ya;lia).
   destruct (lin3xx3_read.read_two P f Kd n g0 gs r0 g Fo Fit Last Kb Nb Sum R0 Fe 9 y s (proj1 Rk) (proj2 Rk) ltac:(lia) Lim Ar) as (o & l & e & Run & Mg & D).
   change (rN g) with (lin3e105_skel.rN g) in Mg. rewrite Yr in Mg.
   pose proof (lin3f27_link.limit_mono P (2*P+1) ltac:(lia)) as L2.
   assert (WE:lin3e723_train.wideEnough P (y+2*P+7)) by (unfold lin3e723_train.wideEnough;lia).
   destruct (lin3xs6_z_e734_frozen.variable_B (9+1) P (y+2*P+7) e gf ltac:(lia) Ch WE Pb Mg) as (fe & Xo & F). rewrite Rb in F.
   do 2 eexists. exists fe. split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ Run (lin3i03_meter.vobjXM_ok _ _ _ Xo))|]. split.
   + unfold lin3xs6_z_i42_link.stateG. cbn [fst snd]. replace (y+(4*P+11)) with (y+2*P+7+PEof P) by (unfold PEof;lia). exact F.
   + intro X. rewrite D,lin3h97_link.frozen_view. reflexivity.
Qed.
Section Fall.
Hypothesis Sl : exists a b G,highSlot P x a b G.
Hypothesis J : k+5+(P-f)<P.
Hypothesis Hi : (512*scale P<15*lin3e772_index.chargeAt P x)%Z.
Hypothesis X9 : (x<=9*scale P)%Z.
Hypothesis Deep : lin3xx3_deep.deepFall P f x.
Theorem fall_numbers : let '(ws,(q,n,T,v)):=cascadeH P (P-f-1) x in
 length (sixLabel P::ws)=P-f /\ f+1<=n<=P /\ q+n=P+f /\ Forall (fun m=>scale f+2<=m<=64*(scale P*scale P))%Z (ws++[v]) /\
 (scale f<= -T-8*Z.of_N (LpN q)-6<=64*(scale P*scale P))%Z /\ ((-T-8*Z.of_N (LpN q)-6) mod 4=2)%Z /\ fellAll q T.
Proof.
 destruct Sl as (a0 & b0 & G & Sl0). exact (lin3xx3_deep.deep_numbers P f (k+5) x a0 b0 G Fo Rg M4 ltac:(lia) J fam_x Sl0 Hi (conj X0 X9) Deep).
Qed.
Theorem read_fall : readAt P (backB (fun p=>leanBack p (P-f-1)) P x a b) exitF growF /\ 1<=growF<=4*P+13.
Proof.
 split;[|unfold growF;destruct b;lia]. pose proof fall_numbers as Nm. pose proof Fo as (_ & Fl1 & Fl2 & _). assert (Fl3:2*f<=P) by (pose proof (Nat.div_mod_eq P 2);lia). pose proof (proj1 Rg) as Big.
 intros y s Y Lim Fr. destruct fee_some as (g & Sg).
 destruct (cascadeH P (P-f-1) x) as [ws [[[q n] T] v]] eqn:Ec. destruct Nm as (Len & N & Q & All & Rb & Rm & _).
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
 destruct (two_tape q n g0 gs r0 y s Ld Le ltac:(lia) ltac:(lia) ltac:(lia) (conj Rf (mod4_two _ Rz Rm)) Y Lim Fr) as (o & l & e & Run & Mg & D).
 exists o,l,e. split;[exact Run|]. split;[exact Mg|]. intro X. rewrite <-(D X). rewrite Sg. unfold lin3yb1_mway.backB. unfold leanBack. rewrite Ec. fold ds. rewrite Ed. reflexivity.
Qed.
End Fall.
Section Lean.
Variable j : nat.
Hypothesis Lo : (867*scale P<=100*x)%Z.
Hypothesis Hi : (x+8*Z.of_N (LpN f)<=tollL P)%Z.
Hypothesis Kb : 1<=j<P.
Hypothesis Dk : (0<=lin3e108_end.UKg j-(lin3e108_end.UKg P-x))%Z.
Theorem read_lean : readAt P (fun R=>trailRuns [sixGap P] (lin3exi_walk.leanRear P x j a b R)) exitF growF /\ 1<=growF<=4*P+13.
Proof.
 split;[|unfold growF;destruct b;lia]. pose proof (proj1 Rg) as Big.
 intros y s Y Lim Fr. destruct (lin3xx3_fall.lead_fit P f j x Fo Rg Lo Hi Kb Dk) as (Fit & Ln & Le). pose proof (lin3xx3_fall.lead_rest P f j x Fo Rg Lo Hi Kb Dk) as R0.
 assert (E:lin3exi_bottom.leadU P j x=sixGap P::lin3e108_l1.leanGs j (P-j-1) (Z.to_N (3*(tollL P-x)+14))) by reflexivity.
 rewrite E in Fit,Ln,Le. set (gs:=lin3e108_l1.leanGs j (P-j-1) (Z.to_N (3*(tollL P-x)+14))) in *. set (r0:=Z.to_N (Z.of_N (sixGap P)-4*(tollL P-x)-12)) in *.
 assert (Hh:f+1<=P<=P) by (destruct Fo as (_ & ? & ? & _);pose proof (Nat.div_mod_eq P 2);lia).
 assert (Sum:length (sixGap P::gs)+j+P=2*P+2) by (rewrite Ln;clear - Kb;lia).
 assert (Kc:1<=j<=2*P) by (clear - Kb;lia).
 destruct (two_tape j P (sixGap P) gs r0 y s Fit Le Kc Hh Sum R0 Y Lim Fr) as (o & l & e & Run & Mg & D).
 exists o,l,e. split;[exact Run|]. split;[exact Mg|]. intro X. rewrite <-(D X). rewrite (lin3exi_bottom.rear_shape P j x a b X),E. reflexivity.
Qed.
End Lean.
End Odd.
(* THE EVEN DATE *)
Section Even.
Variables (k f:nat) (x:Z) (G:N) (b:option N) (j:nat).
Local Notation P := (upperP k).
Hypothesis K : 7<=k.
Hypothesis Rg : lin3e38_sz.RegSz P.
Hypothesis Fo : lin3xx3_fit.floorOK P f.
Hypothesis Sa : evenSlot P G b.
Hypothesis Lo : (AP P<x)%Z.
Hypothesis Hi : (x+8*Z.of_N (LpN f)<=tollL P)%Z.
Hypothesis Kb : 1<=j<P.
Hypothesis Dk : (0<=lin3e108_end.UKg j-(lin3e108_end.UKg P-x))%Z.
Definition evenF : lin3f27_link.front := match b with None => FV | Some _ => F1 end.
Definition evenG : nat := lin3xx4_read.growE P b.
Theorem read_even : readAt P (fun R=>trailRuns [sixGap P] (lin3xt2_walk.leanRearG P x G j None b R)) evenF evenG /\ 1<=evenG<=4*P+13.
Proof.
 split;[|unfold evenG,lin3xx4_read.growE;destruct b;lia]. intros y s Y Lim Fr. pose proof (proj1 Rg) as Big. destruct Sa as (_ & G1 & G2 & Wd).
 pose proof (lin3e38_sz.KR_R _ Rg) as K1. pose proof (lin3e38_sz.UK_R _ Rg) as U1. pose proof (lin3e38_sz.L_A _ Rg) as L1. pose proof (lin3e38_sz.A_big _ Rg) as A1. pose proof (lin3e38_sz.AP_R _ Rg) as A2. pose proof (lin3e38_sz.n_A _ Rg) as N1.
 assert (TE':tollL P=(8*Z.of_N (LpN P)-3*Z.of_nat P-4)%Z) by exact U1.
 assert (N2:(3*tollL P-3*x<=8*4^Z.of_nat P+100*Z.of_nat P)%Z) by lia. assert (N5:(4^Z.of_nat P<=KR P)%Z) by lia.
 assert (Rk:lin3xs6_z_f10_guard.rOK 9 /\ lin3xs6_z_f10_guard.rOK (9+1)) by (unfold lin3xs6_z_f10_guard.rOK;lia).
 destruct (Z_le_gt_dec (867*4^Z.of_nat P) (100*x)) as [H|H].
 - destruct (lin3xx4_read.read_even P f j x Fo Rg Big N2 H Hi Kb Dk G N5 G1 G2 9 b y s (proj1 Rk) (proj2 Rk) Wd ltac:(lia) ltac:(lia) Fr) as (o & l & e & Run & Mg & D).
   exists o,l,e. split;[exact Run|]. split;[|exact D]. unfold evenF,evenG. unfold lin3xt2_read.frontE in Mg. destruct b;exact Mg.
 - destruct (lin3ya8_z_xt2_read.read_even P j x Big N2 ltac:(lia) Kb Dk G N5 G1 G2 9 b y s (proj1 Rk) (proj2 Rk) Wd ltac:(lia) ltac:(lia) Fr) as (o & l & e & Run & Mg & D).
   exists o,l,e. split;[exact Run|]. split;[|exact D]. unfold evenF,evenG. unfold lin3xt2_read.frontE in Mg. destruct b;exact Mg.
Qed.
End Even.
