(* lin3xt2_even (part law, MISSING ROOT at an EVEN date, pinch and fold): THE ROOT PART.
   evenBand k : AP < contact <= 10.66 X  (X = 4^P; the toll is 10.667 X)
   even_law   : from the level's root arrival to the stop site, the lean rear under the root row (RootLawG)
   even_walk  : the register walks the root row and the lean rear, front FV (C = 0 mod 4) or F1 (C = 2 mod 4), at one or two visits of the stop (WalkG)
   so evenR is a root part of the product lin3xt2_prod.parts_levelG.  The level is a variable. *)
From L3 Require lin3e727_six lin3e669_origin lin3e551_gap lin3e257_gate lin3e38_k2 lin3w23_marker lin3e83_law lin3i20_kinds lin3e669_align lin3e9_inv lin3xt2_walk lin3xt2_root lin3xt2_read lin3xt2_site lin3xt2_layers lin3xt2_prod lin3xs4_parts lin3xs4_stop lin3v15_root lin3v13_scan lin3v13_link lin3v10_fold lin3i09_trail lin3i08_join lin3i03_meter lin3i42_link lin3h97_link lin3h97_row lin3h97_scan lin3f27_link lin3x05_one lin3x05_guard lin3xe3_root lin3xe3_num lin3exi_bottom lin3e722_cap lin3e722_price lin3e735_fee lin3e735_full lin3e38_sz lin3e42_fast lin3e93_sweep lin3e108_end lin3e716_rear lin3e716_iter lin3e720_land lin3e786_switch lin3e786_fields lin3e504_class lin3e504_hist lin3e675_drop lin3e695_drop lin3e695_base lin3e257_measured lin3e257_gate lin3e259_index lin3e671_law lin3e714_train lin3e699_guard lin3v11_tie lin3i09_slots lin3h99_word lin3f10_guard lin3e548_cut lin3e668_law lin3e720_law.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone lin3e35_kap lin3e41_tow lin3e221_loop lin3e223_place lin3e227_upper lin3e525_tick lin3e573_order lin3e659_bound lin3e671_law lin3e699_guard lin3e714_train.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lastTurn valueAt wideMarker lin3e93_sweep.p4 lin3e111_marg.BQ lin3e720_land.slots tollL AP KR lin3xt2_walk.leanRearG lin3e786_switch.secondOut lin3e716_rear.fall upperP lin3e735_fee.middleFee lin3e288_reserve.save.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation contact := lin3x05_guard.contact.
Local Notation slots := lin3e720_land.slots.
Local Notation low k := (lin3e257_measured.lowD k 3).
Local Notation seed k := (lin3e504_hist.due k 0).
Local Notation mk2 := (lin3e259_index.markerAt 2).
Definition evenBand k : Prop := lin3xt2_root.missE k /\ (100*contact k<=1066*4^Z.of_nat (upperP k))%Z.
(* what the contact leaves under the root row, over any rows X *)
Definition leanB k (X:list run) : list run := let P:=upperP k in let '(_,G,a,b):=slots k (rootDate k) in
 trailRuns [sixGap P] (lin3xt2_walk.leanRearG P (contact k) G (lin3e716_rear.fall (low k) (contact k)) a b X).
Lemma bottom_is k U : lin3xt2_root.leanBottomE k U=leanB k (lin3e786_switch.secondOut k (rootDate k) U).
Proof. unfold lin3xt2_root.leanBottomE,leanB. cbv zeta. destruct (slots k (rootDate k)) as [[[m G] a] b]. reflexivity. Qed.
Definition evenFront k : lin3f27_link.front := match snd (slots k (rootDate k)) with None => FV | Some _ => F1 end.
Definition evenR k : lin3xt2_prod.rootG := lin3xt2_prod.mkG (S (rootDate k)) (mk2 (rootDate k)) (leanB k) (evenFront k).
(* the middle fee is far above KR + toll *)
Lemma middle_big P v : lin3e42_fast.RegA P -> lin3e722_price.earlyPrice P v -> (KR P+tollL P<=Z.of_N (lin3e735_fee.middleFee P v))%Z.
Proof.
 intros R (B & _ & _). pose proof (proj1 R) as H. pose proof (lin3e722_cap.og_full P R) as O. cbv zeta in O. pose proof (lin3e38_sz.A_big _ H) as A.
 pose proof (lin3e38_sz.KR_R _ H) as K1. pose proof (lin3e38_sz.UK_R _ H) as U1. pose proof (lin3e38_sz.L_A _ H) as L1.
 Local Transparent lin3e735_fee.middleFee tollL.
 unfold tollL. unfold lin3e735_fee.middleFee. rewrite Z2N.id by nia. nia.
Qed.
Local Opaque lin3e735_fee.middleFee tollL.
Lemma scale_big P : 976<=P -> (1000*4^Z.of_nat P<=lin3e93_sweep.p4 (Pnx P))%Z.
Proof.
 intro B. rewrite lin3e93_sweep.p4_eq. replace (Z.of_nat (Pnx P)) with (5+(Z.of_nat P+(3*Z.of_nat P+3)))%Z by (unfold Pnx;lia).
 rewrite !Z.pow_add_r by lia. change (4^5)%Z with 1024%Z.
 pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(lia) ltac:(lia)). pose proof (Z.pow_pos_nonneg 4 (3*Z.of_nat P+3) ltac:(lia) ltac:(lia)). nia.
Qed.
Lemma slot_even k : 7<=k -> rootDate k mod 2=0 -> exists m G b,slots k (rootDate k)=(m,G,None,b) /\ (KR (upperP k)+tollL (upperP k)<=Z.of_N G)%Z /\
 (Z.of_N G<=64*lin3e93_sweep.p4 (Pnx (upperP k)))%Z /\ lin3xt2_read.wordOK (upperP k) G b.
Proof.
 intros K Ev. set (C:=rootDate k) in *. pose proof (root_date k K) as F. fold C in F. pose proof (lin3x05_one.root_large k K) as L12. fold C in L12.
 pose proof (lin3v15_root.root_slots_any k C K F L12) as Bg. pose proof (lin3e42_fast.regA_PL k 1 ltac:(lia)) as RA. change (lin3e42_fast.RegA (upperP k)) in RA.
 pose proof (proj1 RA) as Rg. pose proof (lin3xe3_root.big_up k K) as Big. pose proof (scale_big _ Big) as Sb.
 destruct (lin3xt2_root.even_four C Ev) as [M|M].
 - pose proof (lin3i20_kinds.slots_zero k C L12 M) as E. cbv zeta in E. rewrite E in Bg|-*. do 3 eexists. split;[reflexivity|].
   cbn [lin3i42_link.botOKG lin3xt2_read.wordOK] in *. destruct Bg as ((R1 & T1) & _). destruct R1 as (A1 & A2).
   split;[|split;[exact A2|exact T1]].
   pose proof (lin3e38_sz.KR_R _ Rg). pose proof (lin3e38_sz.UK_R _ Rg) as U1. pose proof (lin3e38_sz.L_A _ Rg). pose proof (lin3e38_sz.A_big _ Rg).
   Local Transparent tollL. unfold tollL. lia.
 - pose proof (lin3i09_slots.slots_two k C L12 M) as E. cbv zeta in E.
   set (u:=S (lin3e668_law.finalCall C)) in E. set (v:=lin3e551_gap.launch u) in E.
   assert (V:v+2=C).
   { unfold v,u,lin3e551_gap.launch,lin3e668_law.finalCall. pose proof (Nat.div_mod (C-12) 4 ltac:(lia)).
     pose proof (Nat.div_mod C 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (C-12) 4 ltac:(lia)). lia. }
   rewrite E in Bg|-*. do 3 eexists. split;[reflexivity|].
   cbn [lin3i42_link.botOKG lin3xt2_read.wordOK] in *. destruct Bg as (_ & _ & ((_ & A2) & T1) & Pb & Ch & Rb).
   split;[|split;[pose proof (lin3f27_link.p4_nonneg (Pnx (upperP k)));lia|exact (conj T1 (conj Pb (conj Ch Rb)))]].
   apply (middle_big _ _ RA). 
   change (lin3e257_gate.scaleR (low k) (lin3e504_hist.due k v)) with (lin3e27_geo.lam2*lin3e504_hist.due k v+lin3e38_k2.kap2K k)%Z.
   rewrite <-(lin3e504_hist.due_step k v ltac:(lia)).
   assert (M1:S (mk2 v)=mk2 (S v)).
   { unfold v,lin3e551_gap.launch,lin3e259_index.markerAt. rewrite !Nat.sub_diag,!Nat.add_0_l.
     pose proof (Nat.div_mod (4*S (S u)+1) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (4*S (S u)+1) 2 ltac:(lia)).
     pose proof (Nat.div_mod (S (4*S (S u))+1) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (S (4*S (S u))+1) 2 ltac:(lia)). lia. }
   rewrite M1. exact (lin3e722_price.earlier k C (S v) K F ltac:(lia) ltac:(lia)).
Qed.
Local Transparent lin3e716_rear.fall.
Lemma band_nums k : 7<=k -> rootDate k mod 2=0 -> evenBand k -> let P:=upperP k in let x:=contact k in let K:=lin3e716_rear.fall (low k) x in
 976<=P /\ (3*tollL P-3*x<=8*4^Z.of_nat P+100*Z.of_nat P)%Z /\ 1<=K<P /\ (0<=lin3e108_end.UKg K-(lin3e108_end.UKg P-x))%Z /\ (4^Z.of_nat P<=KR P)%Z.
Proof.
 intros K7 Ev (Pr & Hi) P x K. pose proof (root_date k K7) as F. pose proof (lin3xe3_root.big_up k K7) as Big. split;[exact Big|].
 pose proof (lin3e42_fast.regA_PL k 1 ltac:(lia)) as (Rg & _). change (lin3e38_sz.RegSz P) in Rg.
 pose proof (lin3e38_sz.KR_R _ Rg) as K1. pose proof (lin3e38_sz.UK_R _ Rg) as U1. pose proof (lin3e38_sz.L_A _ Rg) as L1. pose proof (lin3e38_sz.A_big _ Rg) as A1. pose proof (lin3e38_sz.AP_R _ Rg) as A2.
 pose proof (lin3e38_sz.n_A _ Rg) as N1. unfold lin3xt2_root.missE in Pr. fold P x in Pr.
 split;[unfold tollL in *;lia|].
 destruct (lin3xt2_root.even_half _ Ev) as (E1 & _).
 pose proof (lin3x05_one.root_large k K7) as L12. pose proof (lin3e669_origin.bottom_age k _ K7 F) as Age.
 assert (Res:(x mod lin3e9_inv.mZ (dh (low k))=dc (low k))%Z).
 { unfold x,lin3x05_guard.contact. rewrite E1. pose proof (Nat.Div0.mul_div_le (rootDate k) 2) as HD. rewrite lin3e669_origin.bottom_price by lia.
   exact (proj2 (lin3e504_class.marker_class k (S (rootDate k)) (rootDate k/2) ltac:(lia) ltac:(lia)) ltac:(lia)). }
 destruct (proj2 (lin3e695_drop.aligned_drop (low k) x (lin3e695_base.root_lined k K7) Res Pr)) as (B1 & B2 & _).
 split;[exact B1|]. split;[exact B2|]. lia.
Qed.
Local Opaque lin3e716_rear.fall.
Theorem even_law n0 : let k:=level (S n0) in 7<=k -> rootDate k mod 2=0 -> lin3xt2_root.missE k -> lin3xt2_prod.RootLawG n0 (rootDate k) (evenR k).
Proof.
 intros k K Ev Pr U c At. destruct (lin3xt2_root.root_leanE (S n0) U c K Ev Pr At) as (mid & R1 & (R & w & On & Kp)). fold k in On,Kp.
 assert (L:lin3xt2_site.leftAt (S n0) (lin3xt2_root.leanBottomE k U) mid).
 { exists R,w. split;[exact On|]. fold k. rewrite (proj1 (lin3xt2_root.even_half _ Ev)). rewrite (proj2 (lin3xt2_root.even_half _ Ev)) in Kp. exact Kp. }
 destruct (lin3xt2_site.left_site (S n0) _ mid K L) as (dst & R2 & S2). fold k in S2. exists dst. split;[exact (progress_trans _ _ _ _ R1 R2)|].
 rewrite bottom_is in S2. exact S2.
Qed.
Theorem even_walk n0 z mm : let k:=level (S n0) in k=z+7 -> (64<=lin3e83_law.pK k)%Z -> 2*(8*k+64)<=rootDate k -> rootDate k+3<=lastTurn k -> rootDate k mod 2=0 -> evenBand k ->
 lin3xs4_parts.Vis n0 mm -> lin3xt2_prod.WalkG n0 mm (evenR k).
Proof.
 intros k Kz P64 BigC Late Ev Bd V. assert (K:7<=k) by (clear - Kz;lia).
 set (C:=rootDate k) in *. set (q:=lastTurn k) in *. set (d:=low k). set (r:=seed k). set (P:=upperP k).
 pose proof (root_date k K) as F. fold C in F. pose proof (lin3w23_marker.last_marker k K P64) as Mq. fold q d r in Mq.
 change (mm=S q \/ (mm=S (S q) /\ 0<wideMarker d r (S q))) in V.
 destruct (lin3xt2_layers.even_mark C Ev) as (Mh & _ & E2).
 assert (Mm:S q<=mm<=S (S q)) by (destruct V as [->|(-> & _)];lia).
 assert (Pm:0<wideMarker d r (mm-1)).
 { destruct V as [->|(-> & J)];[replace (S q-1) with q by lia;exact Mq|replace (S (S q)-1) with (S q) by lia;exact J]. }
 unfold lin3xt2_prod.WalkG,evenR. cbn [lin3xt2_prod.gU lin3xt2_prod.gH lin3xt2_prod.gB lin3xt2_prod.gF]. fold k. fold C q d r P.
 split;[lia|]. split;[lia|]. exists (mm-S C). split;[lia|]. split;[lia|].
 intros fr y s Nf Lo Hi Fs. unfold lin3xt2_prod.walkB in *. cbn [lin3xt2_prod.gU] in *. fold k in Hi|-*. fold P C in Hi|-*.
 pose proof (proj1 Bd) as Pr. unfold lin3xt2_root.missE,lin3x05_guard.contact in Pr. fold C in Pr. rewrite Mh in Pr.
 pose proof (lin3xt2_layers.even_layers k (mm-1) K ltac:(fold C;lia) Pm Ev Pr) as Gd. fold C d r in Gd. replace (S (mm-1-S C)) with (mm-S C) in Gd by lia.
 pose proof (lin3v13_scan.savedV_le _ _ _ _ _ Gd) as Sv.
 remember (mm-S C) as t eqn:Et. destruct t as [|a];[exfalso;clear - Et Late Mm;lia|].
 set (sc:=lin3e716_iter.savedCount d r (S C) (mk2 C) (S a)) in *.
 change (dP d) with P in *.
 set (fb:=match fr with lin3f27_link.F1=>true | _=>false end).
 assert (M0:lin3e727_six.funding 9 fb P (y+sc) 3 s) by (unfold fb,lin3h97_link.frontS in *;destruct fr;[exact Fs|exact Fs|congruence]).
 assert (HP:P<=Pnx P) by (unfold Pnx;clear;lia).
 pose proof (lin3xe3_root.big_up k K) as BP. fold P in BP.
 destruct (lin3v13_scan.rewind_v d r (S C) (lin3i09_trail.root_row_ok k (S C) K ltac:(fold C;lia)) 9%Z (S C) (mk2 C) (S a) ltac:(lia) (le_n _) Gd fb (y+sc) s ltac:(lia)
   ltac:(change (dP d) with P;fold sc;clear - Hi Mh E2;lia) M0) as (o1 & l1 & e1 & y1 & Run1 & M1 & Sz & D1).
 change (dP d) with P in M1,Sz. fold sc in Sz.
 destruct (band_nums k K Ev Bd) as (_ & N2 & N3 & N4 & N5). fold P in N2,N3,N4,N5.
 destruct (slot_even k K Ev) as (m & G & b & Es & G1 & G2 & Wd). fold C in Es. fold P in G1,G2,Wd.
 assert (Ar:lin3xt2_read.arrives P 9 y1 e1).
 { unfold lin3xt2_read.arrives. destruct ((match a with 0=>negb fb | S _=>true end) && lin3v13_scan.tightAt d r (S C) (mk2 C))%bool;cbn [lin3v13_scan.endF] in M1;[right|left];exact M1. }
 destruct (lin3xt2_read.read_even P (lin3e716_rear.fall d (contact k)) (contact k) BP N2 (proj2 Bd) N3 N4 G N5 G1 G2 9 b y1 e1 ltac:(unfold lin3f10_guard.rOK;lia) ltac:(unfold lin3f10_guard.rOK;lia) Wd
   ltac:(clear - Sz Lo;lia) ltac:(clear - Sz Hi Mh E2;lia) Ar) as (o2 & l2 & e2 & Run2 & M2 & D2).
 assert (Gr:lin3xt2_read.growE P b<=3*P+9) by (unfold lin3xt2_read.growE;destruct b;lia).
 do 3 eexists. exists (y1+lin3xt2_read.growE P b).
 split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ Run1 Run2)|].
 split;[unfold evenFront;fold C;rewrite Es;cbn [snd];unfold lin3xt2_read.frontE in M2;destruct b;exact M2|].
 split;[clear - Sz;lia|]. split;[clear - Sz Gr Mh E2;lia|]. split;[clear - Sz;lia|].
 intro X. rewrite D1. unfold leanB. cbv zeta. fold C. rewrite Es. rewrite D2. reflexivity.
Qed.
