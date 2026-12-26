(* lin3xx3_high (lin3xx3, 2026-12-25): lin3xv9_high.high_facts, high_read, high_walk and lin3xv9_three.high_read_three, high_walk_three for every strip S i with S i + f <= P, f any floor (lin3xx3_fit.floorOK); there S i <= P/2.
   Made by work/lin3xx3/gen.py; only the bound changed. *)
From L3 Require lin3s7_blk lin3xv7_root lin3xv7_three lin3xv9_walk lin3e695_drop lin3e695_band lin3e695_base.
From L3 Require lin3ya8_z_xt2_prod lin3xs6_z_e714_reserve lin3xs6_z_f10_guard lin3xs6_z_e727_six lin3xs6_z_h97_link lin3xs6_z_v13_scan lin3xs6_z_i42_link lin3ya8_z_xu3_core lin3ya8_z_xu3_back lin3xu3_core.
From L3 Require lin3xt2_prod lin3xt2_site lin3xt2_read lin3xf1_root lin3x05_guard lin3x05_slot lin3x05_one lin3xe3_root lin3xu2_root lin3xu2_enter lin3xu9_visit lin3xu9_cast lin3xu9_res lin3xu3_back lin3xv7_num lin3xv7_read lin3v13_scan lin3v13_link lin3xs4_parts lin3w23_marker lin3e83_law lin3e727_six lin3i09_trail lin3h97_link lin3i03_meter lin3e716_iter lin3e720_land lin3e786_switch lin3e504_hist lin3e669_origin lin3e669_align lin3exk_root lin3exk_contact lin3xd0_row lin3xt9_core.
From L3 Require lin3xx3_fit lin3xv9_high lin3xv9_three.
From L3 Require lin3xv7_three lin3xu3_coll lin3e38_lvk lin3e724_tok lin3e722_place lin3e722_price lin3i24_root lin3xd0_room lin3e271_full lin3e42_fast lin3f23_bottom lin3e723_intro lin3e229_hit.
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
Local Notation highB := lin3xv9_high.highB.
Local Notation highR := lin3xv9_high.highR.
Local Notation high_slot := lin3xv9_high.high_slot.
Local Notation odd_one := lin3xv9_high.odd_one.
Theorem high_facts k f i : let P:=upperP k in let x:=contact k in 7<=k -> rootDate k mod 2=1 -> k+5+S i<P -> S i+f<=P -> lin3xx3_fit.floorOK P f -> lin3xu2_root.pastSlot k -> onStrip P (S i) x ->
 let '(ws,(q,n,T,v)):=cascadeH P i x in
 length (sixLabel P::ws)=S i /\ 1<=n<=P /\ q=P-S i+(P-n) /\ Forall (lin3xx3_fit.fitF P f) (List.map (fun m=>Z.to_N (m-2)) (List.app (sixLabel P::ws) [v])) /\
 lin3xx3_fit.fitF P f (Z.to_N (shortToken q n T-2)) /\ rN (Z.to_N (shortToken q n T-2))=0 /\
 (0<=shortCost (P+(P-n)) n T<=274*(scale P*scale P))%Z /\ (shortCost (P+(P-n)) n T mod 4=0)%Z /\
 (n,T)=fst (lin3e775_law.priceSeek P (lowered P (S i) x)) /\ lin3xu3_num.stopAt P n T.
Proof.
 intros P x K Odd J J2 Fo Ps On. destruct (lin3xv7_root.root_nums k K Odd) as (Rg & Ch & M4 & X3 & X0). fold P x in Rg,Ch,M4,X3,X0.
 destruct (high_slot k K Odd Ps) as (a & b & G & Sl). fold P x in Sl. destruct Ps as (Pr & _). fold P x in Pr.
 pose proof (root_date k K) as F. pose proof (lin3xe3_root.root_residue k (rootDate k) K F Odd) as Res.
 pose proof (lin3xu2_enter.windowed_root k x ltac:(lia) Res) as W. change (lin3e38_lvl.PL k 1) with P in W.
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
 pose proof (lin3xu9_visit.high_visit _ lin3xu9_res.res_good P (k+5) x a b G i (p4 f+2)%Z (64*p4 (Pnx P))%Z ltac:(lia) J (lin3xu9_cast.fam_windowed P (k+5) x W) Sl On Lo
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
(* the reading, any fee whose rest holds the word of the rung ITSELF (size 2P + 1 - i) with residue r *)
Theorem high_read x0 mg k f i g r y s : let P:=upperP k in let x:=contact k in x0<=1 -> 7<=k -> rootDate k mod 2=1 -> k+5+S i<P -> S i+f<=P -> lin3xx3_fit.floorOK P f -> lin3xu2_root.pastSlot k -> onStrip P (S i) x ->
 (let '(_,(q,n,T,_)):=cascadeH P i x in lin3xv7_num.roomAt P (2*P+2-S i) (lin3xv7_num.restRung g q n T) r) ->
 lin3xs6_z_f10_guard.rOK mg -> lin3xs6_z_f10_guard.rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+4*P+13<=limit P -> lin3ya8_z_xu3_core.frontX x0 mg P y s ->
 exists o l e,lin3xu3_core.StepX x0 s o l e /\ lin3xs6_z_e714_reserve.margin (mg+1) (p4 (Pnx P)) lin3e93_sweep.K1 (1-x0) (y+2*P+6+x0) r e /\
  forall R,den (highBack P i x g R) 0inf=o (den R 0inf).
Proof.
 intros P x X01 K Odd J J2 Fo Ps On Rm R0 R1 Y Lim Fr. pose proof (high_facts k f i K Odd J J2 Fo Ps On) as Fa. fold P x in Fa.
 destruct (lin3xv7_root.root_nums k K Odd) as (Rg & _ & M4 & _). fold P in Rg,M4. pose proof (proj1 Rg) as Big.
 unfold highBack. destruct (cascadeH P i x) as [ws [[[q n] T] v]]. destruct Fa as (Len & N & Q & All & Tk & T0 & Cb & C4 & _).
 unfold dropped,shortTape. assert (Lm:length (List.map (fun m=>Z.to_N (m-2)) (List.app (sixLabel P::ws) [v]))=S (S i)) by (rewrite length_map,length_app;cbn [length] in *;lia).
 destruct (List.map (fun m=>Z.to_N (m-2)) (List.app (sixLabel P::ws) [v])) as [|m0 ms] eqn:Em;[discriminate|].
 replace (q+n+3) with (S (2*P+2-S i)) by lia.
 exact (lin3xx3_fit.read_drops x0 mg P f m0 ms (2*P+2-S i) _ _ r y s X01 Fo R0 R1 All Tk T0 ltac:(lia) ltac:(rewrite Lm;lia) Rm Y Lim Fr).
Qed.
Theorem high_walk n0 z mm f i : let k:=level (S n0) in let P:=upperP k in k=z+7 -> (64<=lin3e83_law.pK k)%Z -> 2*(8*k+64)<=rootDate k -> rootDate k mod 4=1 -> k+5+S i<P -> S i+f<=P -> lin3xx3_fit.floorOK P f -> lin3xu2_root.pastSlot k -> onStrip P (S i) (contact k) ->
 lin3xs4_parts.Vis n0 mm -> lin3ya8_z_xt2_prod.WalkG n0 mm (highR k i F1).
Proof.
 intros k P Kz P64 BigC M J J2 Fo Ps On V. assert (K:7<=k) by lia. pose proof (odd_one _ M) as Odd. pose proof (proj1 Ps) as Cap. cbv zeta in Cap. fold P in Cap.
 apply (lin3xv9_walk.walk_over n0 z mm (highB k i) F1 (2*P+7) Kz P64 BigC Odd Cap ltac:(fold k P;lia));[|exact V]. fold k P.
 intros y s Y Lim Fr. destruct (lin3xu3_back.root_fee k K Odd M) as (g & S1 & ((Fl & Fu) & Fr3)). fold P in Fl,Fu.
 destruct (lin3xv7_root.root_nums k K Odd) as (Rg & Ch & M4 & _). fold P in Rg,Ch,M4.
 assert (Rm:let '(_,(q,n,T,_)):=cascadeH P i (contact k) in lin3xv7_num.roomAt P (2*P+2-S i) (lin3xv7_num.restRung g q n T) 3).
 { pose proof (high_facts k f i K Odd J J2 Fo Ps On) as Fa. fold P in Fa. destruct (cascadeH P i (contact k)) as [ws [[[q n] T] v]]. destruct Fa as (_ & N & Q & _ & _ & _ & Cb & C4 & _). subst q.
   exact (lin3xv7_num.rung_rest P (S i) n T g 3 ltac:(lia) ltac:(lia) N ltac:(lia) Fu (proj1 Cb) (lin3xu3_num.rest_ok P g _ Rg Ch M4 Fl Fu Fr3 Cb C4)). }
 destruct (high_read 1 9 k f i g 3 y s ltac:(lia) K Odd J J2 Fo Ps On Rm ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) Y Lim Fr) as (o & l & e & Run & Mg & D).
 exists o,l,e. split;[exact Run|]. split.
 - fold P in Mg. replace (y+(2*P+7)) with (y+2*P+6+1) by lia. exact Mg.
 - intro X. unfold highB. cbv zeta. rewrite S1. exact (D _).
Qed.
Theorem high_read_three k f i y s : let P:=upperP k in 7<=k -> rootDate k mod 4=3 -> k+5+S i<P -> S i+f<=P -> lin3xx3_fit.floorOK P f -> lin3xu2_root.pastSlot k -> onStrip P (S i) (contact k) ->
 Pnx P+36<=y -> y+4*P+13<=limit P -> lin3ya8_z_xu3_core.frontX 1 9 P y s ->
 exists o l e,lin3i03_meter.StepM s o l e /\ lin3xs6_z_i42_link.stateG 10 (Pnx P) (FV,3) (y+(4*P+13)) e /\ forall X,den (lin3xv9_high.highB k i X) 0inf=o (den X 0inf).
Proof.
 intros P K M J J2 Fo Ps On Y Lim Fr.
 assert (Odd:rootDate k mod 2=1) by (pose proof (Nat.div_mod_eq (rootDate k) 4);pose proof (Nat.div_mod_eq (rootDate k) 2);pose proof (Nat.mod_upper_bound (rootDate k) 2 ltac:(lia));lia).
 pose proof (root_date k K) as Dt. pose proof (lin3x05_one.root_large k K) as L12.
 destruct (lin3xv7_root.root_nums k K Odd) as (Rg & Ch & M4 & X3 & X0). fold P in Rg,Ch,M4.
 pose proof (lin3e42_fast.regA_PL k 1 ltac:(lia)) as RA. change (lin3e38_lvl.PL k 1) with P in RA.
 destruct (lin3e722_price.three_prices k (rootDate k) K Dt L12 M) as (_ & Yb & Zb). pose proof (lin3i24_root.third_slots k (rootDate k) ltac:(lia) L12 M) as S3. cbv zeta in S3.
 destruct (lin3i24_root.third_facts k (rootDate k) K Dt L12 M) as (L & _ & Pb & _ & Rb). set (u:=S (lin3e668_law.finalCall (rootDate k))) in *. fold P in L,Pb,Rb,S3,Yb,Zb.
 match type of S3 with _=(_,_,Some ?a,Some ?b) => set (g:=a) in *;set (gf:=b) in * end.
 pose proof (high_facts k f i K Odd J J2 Fo Ps On) as Fa. fold P in Fa.
 destruct (lin3xv7_num.lowered_band P (S i) (contact k) ltac:(lia) X3 On) as (Y3 & LoY & _).
 assert (Fu:(Z.of_N g<=64*p4 (Pnx P))%Z).
 { pose proof (lin3e722_place.good_fee P _ _ RA M4 Yb Zb) as (Fu & _). change (Z.to_N _) with g in Fu. pose proof (lin3f27_link.p4_nonneg (Pnx P)). lia. }
 assert (Rm:let '(_,(q,n,T,_)):=cascadeH P i (contact k) in lin3xv7_num.roomAt P (2*P+2-S i) (lin3xv7_num.restRung g q n T) 1).
 { destruct (cascadeH P i (contact k)) as [ws [[[q n] T] v]]. destruct Fa as (_ & Nn & Qe & _ & _ & _ & Cb & _ & Sk & St). subst q.
   refine (lin3xv7_num.rung_rest P (S i) n T g 1 ltac:(lia) ltac:(lia) ltac:(exact Nn) ltac:(lia) _ (proj1 Cb) _);[exact Fu|]. exact (lin3xv7_three.three_room P _ _ _ n T RA Ch M4 Yb Zb Y3 ltac:(unfold lin3e772_index.chargeAt in LoY;pose proof (lin3e38_sz.n_A P Rg) as NA;change (4^Z.of_nat P)%Z with (scale P) in NA;pose proof (lin3e38_sz.A_big P Rg) as Bg;change (4^Z.of_nat P)%Z with (scale P) in Bg;lia) LoY (lin3xv9_three.rung_low P i _ ltac:(lia) X3 On) Sk St). }
 destruct (high_read 1 9 k f i g 1 y s ltac:(lia) K Odd J J2 Fo Ps On Rm ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) Y Lim Fr) as (o1 & l1 & e1 & R1 & M1 & D1).
 fold P in M1. pose proof (lin3f27_link.limit_mono P (Pnx P) ltac:(unfold Pnx;lia)) as Lm.
 destruct (lin3ya8_z_xu3_core.lone_word (9+1) P 0 (y+2*P+6+1) e1 gf ltac:(lia) ltac:(lia) L M4 Ch ltac:(lia) ltac:(lia) Pb Rb M1) as (e & It & End).
 do 2 eexists. exists e. split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ R1 (lin3xu3_core.itemX 1 _ _ _ It))|]. split.
 - replace (y+(4*P+13)) with (y+2*P+6+1+0+(2*P+3)+3) by lia. exact End.
 - intro X. unfold lin3xv9_high.highB. cbv zeta. rewrite S3. fold P. rewrite D1,lin3f23_bottom.frozen_rear. reflexivity.
Qed.
Theorem high_walk_three n0 z mm f i : let k:=level (S n0) in let P:=upperP k in k=z+7 -> (64<=lin3e83_law.pK k)%Z -> 2*(8*k+64)<=rootDate k -> rootDate k mod 4=3 -> k+5+S i<P -> S i+f<=P -> lin3xx3_fit.floorOK P f -> lin3xu2_root.pastSlot k -> onStrip P (S i) (contact k) ->
 lin3xs4_parts.Vis n0 mm -> lin3ya8_z_xt2_prod.WalkG n0 mm (lin3xv9_high.highR k i FV).
Proof.
 intros k P Kz P64 BigC M J J2 Fo Ps On V.
 assert (Odd:rootDate k mod 2=1) by (pose proof (Nat.div_mod_eq (rootDate k) 4);pose proof (Nat.div_mod_eq (rootDate k) 2);pose proof (Nat.mod_upper_bound (rootDate k) 2 ltac:(lia));lia).
 apply (lin3xv9_walk.walk_over n0 z mm (lin3xv9_high.highB k i) FV (4*P+13) Kz P64 BigC Odd (proj1 Ps) ltac:(fold k P;lia));[|exact V].
 intros y s Y Lim Fr. exact (high_read_three k f i y s ltac:(lia) M J J2 Fo Ps On Y Lim Fr).
Qed.
