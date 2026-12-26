(* lin3xv9_high (lin3xv9, 2026-12-25): THE LADDER PAST AP.  An odd root whose contact x lies past AP (15 A > 480 X) and on strip S i of the ladder: the visit is lin3xu2_root.root_high (proved before).
   New here: the strip between AP and lin3xu2_root.pastSlot is EMPTY (past_slot: the root's residue keeps x at least 14 P + 118 above AP);
   the numbers of the tape (high_facts), its reading (high_read: the same as on every rung, growth 2P + 7), the parts at C = 1 (high_walk) and C = 3 (high_walk_three). *)
From L3 Require lin3s7_blk lin3xv7_root lin3xv7_three lin3xv9_walk lin3e695_drop lin3e695_band lin3e695_base.
From L3 Require lin3ya8_z_xt2_prod lin3xs6_z_e714_reserve lin3xs6_z_f10_guard lin3xs6_z_e727_six lin3xs6_z_h97_link lin3xs6_z_v13_scan lin3xs6_z_i42_link lin3ya8_z_xu3_core lin3ya8_z_xu3_back lin3xu3_core.
From L3 Require lin3xt2_prod lin3xt2_site lin3xt2_read lin3xf1_root lin3x05_guard lin3x05_slot lin3x05_one lin3xe3_root lin3xu2_root lin3xu2_enter lin3xu9_visit lin3xu9_cast lin3xu9_res lin3xu3_back lin3xv7_num lin3xv7_read lin3v13_scan lin3v13_link lin3xs4_parts lin3w23_marker lin3e83_law lin3e727_six lin3i09_trail lin3h97_link lin3i03_meter lin3e716_iter lin3e720_land lin3e786_switch lin3e504_hist lin3e669_origin lin3e669_align lin3exk_root lin3exk_contact lin3xd0_row lin3xt9_core.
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
(* the strip AP < x < 480 X + 60 (9 P + 102) is empty *)
Lemma past_ap k : 7<=k -> rootDate k mod 2=1 -> (AP (upperP k)<contact k)%Z -> (AP (upperP k)+14*Z.of_nat (upperP k)+118<=contact k)%Z.
Proof.
 intros K Odd Lo. pose proof (root_date k K) as F. pose proof (lin3xe3_root.root_residue k (rootDate k) K F Odd) as Res.
 destruct (lin3e695_drop.lined_residue (low k) (contact k) (lin3e695_base.root_lined k K) Res Lo) as (Cl & Gt).
 change (lin3e41_tow.dP (low k)) with (upperP k) in Cl,Gt. unfold lin3e695_band.clearDigit in Cl. cbv zeta in Cl.
 set (u:=lin3e15_cross.uD (lin3e41_tow.dcl (low k))) in *. set (b:=Z.of_N (lin3e15_ucls.ub (lin3e41_tow.dcl (low k)))) in *. set (M:=lin3e9_inv.mZ (lin3e41_tow.dh (low k))) in *.
 assert (U0:(0<=u)%Z) by (unfold u;vm_compute;discriminate). assert (B0:(0<=b)%Z) by (unfold b;lia).
 destruct Cl as (_ & Cl). pose proof (lin3e9_inv.mZ_pos (lin3e41_tow.dh (low k))) as M0. fold M in M0.
 set (v:=(contact k-b-AP (upperP k)-u)%Z) in *. assert (V0:(0<v)%Z) by (unfold v;lia).
 replace (AP (upperP k)+u-(contact k-b))%Z with (-v)%Z in Cl by (unfold v;lia).
 pose proof (Z.div_mod (-v) M ltac:(lia)) as D. pose proof (Z.mod_pos_bound (-v) M ltac:(lia)) as Bd.
 assert (Q0:(-v/M<0)%Z) by (apply Z.div_lt_upper_bound;lia). assert (Q:(-v/M<=-1)%Z) by lia.
 pose proof (Z.mul_le_mono_nonneg_l _ _ M ltac:(lia) Q) as Q2. unfold v in *. lia.
Qed.
Theorem past_slot k : 7<=k -> rootDate k mod 2=1 -> (AP (upperP k)<contact k<tollL (upperP k))%Z -> (contact k<=9*scale (upperP k))%Z -> lin3xu2_root.pastSlot k.
Proof.
 intros K Odd Pr Hi. pose proof (past_ap k K Odd (proj1 Pr)) as Lo. destruct (lin3xv7_root.root_nums k K Odd) as (Rg & _). split;[exact Pr|]. cbv zeta. set (P:=upperP k) in *. set (x:=contact k) in *.
 pose proof (proj1 Rg) as B0. pose proof (lin3e38_sz.UK_R P Rg) as TE. pose proof (lin3e38_sz.AP_R P Rg) as AE. pose proof (lin3e38_sz.L_A P Rg) as LA. pose proof (lin3e38_sz.n_A P Rg) as NA. pose proof (lin3e38_sz.A_big P Rg) as Bg.
 assert (TE':tollL P=(8*Z.of_N (LpN P)-3*Z.of_nat P-4)%Z) by exact TE.
 pose proof (lin3xe3_num.toll_U (P-1)) as T1. pose proof (lin3e108_end.UKg_gen (P-1) ltac:(lia)) as U1. pose proof (lin3e108_end.AP_UKg (P-1) ltac:(lia)) as A1. rewrite U1 in T1,A1.
 pose proof (lin3xe3_num.toll_U P) as T0. pose proof (lin3e108_end.UKg_gen P ltac:(lia)) as U0. rewrite U0 in T0.
 pose proof (lin3s7_blk.LpN_S (P-1)) as L1. replace (S (P-1)) with P in L1 by lia.
 pose proof (lin3xe3_num.kap_small P) as K0. pose proof (lin3xe3_num.kap_small (P-1)) as K1.
 change (4^Z.of_nat P)%Z with (scale P) in *. lia.
Qed.
(* some landing of the contact: the exit slot of the older marker *)
Lemma high_slot k : 7<=k -> rootDate k mod 2=1 -> lin3xu2_root.pastSlot k -> exists a b G,highSlot (upperP k) (contact k) a b G.
Proof.
 intros K Odd (Pr & Lo & Hi). pose proof (root_date k K) as F.
 destruct (lin3xu2_root.high_scan k (rootDate k) K F Odd Pr Lo Hi) as (Scan & LP & _). cbv zeta in Scan,LP.
 set (d:=lowD k 3) in *. set (r:=lin3e504_hist.due k 0) in *. set (rs:=lin3e594_prefix.saved d r (rootDate k) (markerAt 2 (rootDate k))) in *. set (a:=lin3e570_row.rowIn d r (rootDate k)) in *.
 destruct (lin3e669_origin.bottom_ready k K) as [V _]. fold d r in V.
 pose proof (lin3e669_align.floor_value d r (rootDate k) 0 V ltac:(lia)) as A0. rewrite (lin3xu3_back.value_zero d r (rootDate k) (proj1 V)) in A0. fold a in A0.
 change (lin3e41_tow.dlo d) with (lin3e38_fin.lo2K k) in A0. unfold lin3e38_fin.lo2K in A0.
 destruct (enter_row d a rs 0%N 0%N (Z.to_N (a+Z.of_N (lin3e9_unit.bOf (S (lin3e41_tow.dP d)) 0))) Scan (N.le_0_l _) ltac:(rewrite Z2N.id by lia;lia)) as (Bs & u & b & G & _ & _ & Sl & _).
 change (lin3e41_tow.dP d) with (upperP k) in Sl,LP. rewrite LP in Sl. exists u,b,G. exact Sl.
Qed.
Local Opaque upperP.
Theorem high_facts k i : let P:=upperP k in let x:=contact k in 7<=k -> rootDate k mod 2=1 -> k+5+S i<P -> S i<=P/2 -> lin3xu2_root.pastSlot k -> onStrip P (S i) x ->
 let '(ws,(q,n,T,v)):=cascadeH P i x in
 length (sixLabel P::ws)=S i /\ 1<=n<=P /\ q=P-S i+(P-n) /\ Forall (lin3xv7_read.markFit P) (List.map (fun m=>Z.to_N (m-2)) (List.app (sixLabel P::ws) [v])) /\
 lin3xv7_read.markFit P (Z.to_N (shortToken q n T-2)) /\ rN (Z.to_N (shortToken q n T-2))=0 /\
 (0<=shortCost (P+(P-n)) n T<=274*(scale P*scale P))%Z /\ (shortCost (P+(P-n)) n T mod 4=0)%Z /\
 (n,T)=fst (lin3e775_law.priceSeek P (lowered P (S i) x)) /\ lin3xu3_num.stopAt P n T.
Proof.
 intros P x K Odd J J2 Ps On. destruct (lin3xv7_root.root_nums k K Odd) as (Rg & Ch & M4 & X3 & X0). fold P x in Rg,Ch,M4,X3,X0.
 destruct (high_slot k K Odd Ps) as (a & b & G & Sl). fold P x in Sl. destruct Ps as (Pr & _). fold P x in Pr.
 pose proof (root_date k K) as F. pose proof (lin3xe3_root.root_residue k (rootDate k) K F Odd) as Res.
 pose proof (lin3xu2_enter.windowed_root k x ltac:(lia) Res) as W. change (lin3e38_lvl.PL k 1) with P in W.
 pose proof (lin3e38_sz.KR_R P Rg) as KE. pose proof (lin3e38_sz.AP_R P Rg) as AE. pose proof (lin3e38_sz.L_A P Rg) as LA. pose proof (lin3e38_sz.n_A P Rg) as NA. pose proof (lin3e38_sz.A_big P Rg) as Bg.
 change (4^Z.of_nat P)%Z with (scale P) in *.
 pose proof (lin3xv7_read.half_le P) as Hf. rewrite (lin3xv7_root.p4_scale P) in Hf.
 assert (Pn:(p4 (Pnx P)=65536*((scale P*scale P)*(scale P*scale P)))%Z) by apply lin3xu3_num.pnx_big.
 assert (Sq:(1000*scale P<=scale P*scale P /\ scale P*scale P<=(scale P*scale P)*(scale P*scale P))%Z) by (split;nia).
 assert (Lo:(p4 (P/2)+2<=6*Z.of_N (LpN (P-S i))+2)%Z).
 { pose proof (lin3e35_hcr.pow4_L (P-S i)) as E. rewrite <-lin3e93_sweep.p4_eq,lin3e105_skel.p4S' in E.
   pose proof (lin3x11_debris.p4_mono (P/2) (P-S i) ltac:(pose proof (Nat.div_mod P 2 ltac:(lia));pose proof (Nat.mod_upper_bound P 2 ltac:(lia));lia)) as M2.
   pose proof (lin3f27_link.p4_nonneg (P-S i)). pose proof (lin3e35_kap.LpN_lin (P-S i)). lia. }
 assert (Hx:(15*(4*x)<=512*scale P)%Z).
 { pose proof (proj1 (strip_edges P (S i) x ltac:(lia)) On) as [_ E]. pose proof (scale_pos (S i)) as Y0. unfold lin3e772_index.chargeAt in E.
   destruct (Z_le_gt_dec (15*(4*x)) (512*scale P)) as [G0|G0];[exact G0|exfalso].
   assert (E2:(512*scale P*scale (S i)<=15*(12*Z.of_nat P+16+4*x)*scale (S i))%Z) by (apply Z.mul_le_mono_nonneg_r;lia).
   replace ((512*scale (S i)-40)*scale P)%Z with (512*scale P*scale (S i)-40*scale P)%Z in E by ring. pose proof (scale_pos P). lia. }
 pose proof (lin3xu9_visit.high_visit _ lin3xu9_res.res_good P (k+5) x a b G i (p4 (P/2)+2)%Z (64*p4 (Pnx P))%Z ltac:(lia) J (lin3xu9_cast.fam_windowed P (k+5) x W) Sl On Lo
   ltac:(lia) ltac:(lia)) as Vis.
 destruct (cascadeH P i x) as [ws [[[q n] T] v]]. destruct Vis as (Fl & _ & (Nl & _ & _ & All)). pose proof Fl as (Len & _ & _ & N & Q & _).
 destruct (lin3xv7_num.lowered_band P (S i) x ltac:(lia) X3 On) as (_ & LoY & _).
 assert (Y0:(0<=lowered P (S i) x)%Z) by (unfold lin3e772_index.chargeAt in LoY;lia).
 destruct (lin3xv7_num.rung_token P (S i) x n T _ q v Rg Ch M4 ltac:(lia) Y0 X3 On Fl Nl) as ((R0 & Tk) & Cb & C4).
 split;[exact Len|]. split;[exact N|]. split;[lia|]. split;[|split;[|split;[exact R0|split;[exact Cb|split;[exact C4|split;[exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Fl))))))|]]]]]].
 - rewrite Forall_map. cbn [List.app]. constructor.
   + unfold lin3xv7_read.markFit. pose proof (lin3f27_link.p4_nonneg (P/2)). unfold sixLabel. lia.
   + eapply Forall_impl;[|exact All]. intros m Hm. unfold lin3xv7_read.markFit. cbv beta in Hm. rewrite Z2N.id by (pose proof (lin3f27_link.p4_nonneg (P/2));lia). lia.
 - unfold lin3xv7_read.markFit. rewrite (lin3xv7_root.p4_scale P) in Tk. lia.
 - exact (lin3xv7_num.lowered_stop P (S i) x n T _ q v ltac:(lia) ltac:(lia) X3 On Fl Nl).
Qed.
Definition highB k (i:nat) (X:list run) : list run := let P:=upperP k in let '(_,_,a,b):=slots k (rootDate k) in
 match a with Some g => highBack P i (contact k) g (runsB P b X) | None => [] end.
Lemma high_is k i U : lin3xu2_root.bottomOf (fun P=>highBack P i) k U=highB k i (lin3e786_switch.secondOut k (rootDate k) U).
Proof. unfold lin3xu2_root.bottomOf,highB. cbv zeta. destruct (slots k (rootDate k)) as [[[m G] a] b]. reflexivity. Qed.
(* the reading, any fee whose rest holds the word of the rung ITSELF (size 2P + 1 - i) with residue r *)
Theorem high_read x0 mg k i g r y s : let P:=upperP k in let x:=contact k in x0<=1 -> 7<=k -> rootDate k mod 2=1 -> k+5+S i<P -> S i<=P/2 -> lin3xu2_root.pastSlot k -> onStrip P (S i) x ->
 (let '(_,(q,n,T,_)):=cascadeH P i x in lin3xv7_num.roomAt P (2*P+2-S i) (lin3xv7_num.restRung g q n T) r) ->
 lin3xs6_z_f10_guard.rOK mg -> lin3xs6_z_f10_guard.rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+4*P+13<=limit P -> lin3ya8_z_xu3_core.frontX x0 mg P y s ->
 exists o l e,lin3xu3_core.StepX x0 s o l e /\ lin3xs6_z_e714_reserve.margin (mg+1) (p4 (Pnx P)) lin3e93_sweep.K1 (1-x0) (y+2*P+6+x0) r e /\
  forall R,den (highBack P i x g R) 0inf=o (den R 0inf).
Proof.
 intros P x X01 K Odd J J2 Ps On Rm R0 R1 Y Lim Fr. pose proof (high_facts k i K Odd J J2 Ps On) as Fa. fold P x in Fa.
 destruct (lin3xv7_root.root_nums k K Odd) as (Rg & _ & M4 & _). fold P in Rg,M4. pose proof (proj1 Rg) as Big.
 unfold highBack. destruct (cascadeH P i x) as [ws [[[q n] T] v]]. destruct Fa as (Len & N & Q & All & Tk & T0 & Cb & C4 & _).
 unfold dropped,shortTape. assert (Lm:length (List.map (fun m=>Z.to_N (m-2)) (List.app (sixLabel P::ws) [v]))=S (S i)) by (rewrite length_map,length_app;cbn [length] in *;lia).
 destruct (List.map (fun m=>Z.to_N (m-2)) (List.app (sixLabel P::ws) [v])) as [|m0 ms] eqn:Em;[discriminate|].
 replace (q+n+3) with (S (2*P+2-S i)) by lia.
 exact (lin3xv7_read.read_drops x0 mg P m0 ms (2*P+2-S i) _ _ r y s X01 ltac:(lia) R0 R1 All Tk T0 ltac:(pose proof (Nat.div_mod P 2 ltac:(lia));lia) ltac:(rewrite Lm;lia) Rm Y Lim Fr).
Qed.
Definition highR k (i:nat) (f:lin3f27_link.front) : lin3xt2_prod.rootG := lin3xt2_prod.mkG (S (rootDate k)) (mk2 (rootDate k)) (highB k i) f.
Theorem high_law n0 i f : let k:=level (S n0) in 7<=k -> rootDate k mod 2=1 -> k+5+S i<upperP k -> lin3xu2_root.pastSlot k -> onStrip (upperP k) (S i) (contact k) ->
 lin3ya8_z_xt2_prod.RootLawG n0 (rootDate k) (highR k i f).
Proof.
 intros k K Odd J Ps On. apply (lin3xv9_walk.law_over n0 (highB k i) f K Odd). intros U c At. fold k. rewrite <-high_is. exact (lin3xu2_root.root_high (S n0) U c i K Odd J Ps On At).
Qed.
Lemma odd_one m : m mod 4=1 -> m mod 2=1.
Proof. intro M. pose proof (Nat.div_mod_eq m 4). pose proof (Nat.div_mod_eq m 2). pose proof (Nat.mod_upper_bound m 2 ltac:(lia)). lia. Qed.
Lemma odd_three m : m mod 4=3 -> m mod 2=1.
Proof. intro M. pose proof (Nat.div_mod_eq m 4). pose proof (Nat.div_mod_eq m 2). pose proof (Nat.mod_upper_bound m 2 ltac:(lia)). lia. Qed.
Theorem high_walk n0 z mm i : let k:=level (S n0) in let P:=upperP k in k=z+7 -> (64<=lin3e83_law.pK k)%Z -> 2*(8*k+64)<=rootDate k -> rootDate k mod 4=1 -> k+5+S i<P -> S i<=P/2 -> lin3xu2_root.pastSlot k -> onStrip P (S i) (contact k) ->
 lin3xs4_parts.Vis n0 mm -> lin3ya8_z_xt2_prod.WalkG n0 mm (highR k i F1).
Proof.
 intros k P Kz P64 BigC M J J2 Ps On V. assert (K:7<=k) by lia. pose proof (odd_one _ M) as Odd. pose proof (proj1 Ps) as Cap. cbv zeta in Cap. fold P in Cap.
 apply (lin3xv9_walk.walk_over n0 z mm (highB k i) F1 (2*P+7) Kz P64 BigC Odd Cap ltac:(fold k P;lia));[|exact V]. fold k P.
 intros y s Y Lim Fr. destruct (lin3xu3_back.root_fee k K Odd M) as (g & S1 & ((Fl & Fu) & Fr3)). fold P in Fl,Fu.
 destruct (lin3xv7_root.root_nums k K Odd) as (Rg & Ch & M4 & _). fold P in Rg,Ch,M4.
 assert (Rm:let '(_,(q,n,T,_)):=cascadeH P i (contact k) in lin3xv7_num.roomAt P (2*P+2-S i) (lin3xv7_num.restRung g q n T) 3).
 { pose proof (high_facts k i K Odd J J2 Ps On) as Fa. fold P in Fa. destruct (cascadeH P i (contact k)) as [ws [[[q n] T] v]]. destruct Fa as (_ & N & Q & _ & _ & _ & Cb & C4 & _). subst q.
   exact (lin3xv7_num.rung_rest P (S i) n T g 3 ltac:(lia) ltac:(lia) N ltac:(lia) Fu (proj1 Cb) (lin3xu3_num.rest_ok P g _ Rg Ch M4 Fl Fu Fr3 Cb C4)). }
 destruct (high_read 1 9 k i g 3 y s ltac:(lia) K Odd J J2 Ps On Rm ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) Y Lim Fr) as (o & l & e & Run & Mg & D).
 exists o,l,e. split;[exact Run|]. split.
 - fold P in Mg. replace (y+(2*P+7)) with (y+2*P+6+1) by lia. exact Mg.
 - intro X. unfold highB. cbv zeta. rewrite S1. exact (D _).
Qed.
