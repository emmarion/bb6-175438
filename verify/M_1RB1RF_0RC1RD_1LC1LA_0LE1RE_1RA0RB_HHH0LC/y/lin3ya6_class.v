(* lin3ya6_class (stage lin3ya6): THE ROOT COVER IN THE TWO CLASSES of lin3ya6_proot.
     rootB_from, rung_B : the ladder's visit (lin3xu2_root.root_cascade) over ANY bottom: RootLawB of lin3xv7_root.casR.  Its landing never touches row two, so at C = 3 mod 4 the ladder root is DIRECT (front FV), not AGAIN;
     ladder_one_direct, ladder_three_direct, high_direct, edge_again : the parts of lin3xv7_cover and lin3ya6_two in the classes;
     root_classes : every root is direct, or again (C = 3 mod 4, 4 contact <= 23 X), or in one of the four gaps of lin3xv7_cover.root_cover4.  Level a variable, no cap.
   The front FV needs nothing of the rows: a direct root takes RowsOK at every front (lin3ya6_prows.rowsDirect, lin3xv6_cover.rows_cover). *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3ya6_proot lin3ya6_parts lin3ya6_two lin3ya6_k3 lin3ya6_again lin3ya8_z_xv2_cover lin3xv2_cover lin3xv5_cover lin3xv7_cover lin3xv7_root lin3xv7_three lin3xv7_slot lin3xu2_root lin3xu2_core lin3xu2_inst lin3xe3_root lin3exk_root lin3xt2_site lin3xt2_even lin3xt2_prod lin3xi2_seed lin3xs4_roots lin3xs4_parts lin3e83_law.
From L3 Require lin3x05_guard lin3x05_one lin3x05_slot lin3e9_unit lin3e772_index lin3e774_residue lin3e775_seed lin3e776_enough lin3e773_lower lin3e669_origin lin3e716_fields lin3e720_land lin3e786_switch lin3e257_measured lin3e504_hist lin3e259_index lin3e671_law lin3e673_free lin3e672_lean lin3e664_solid lin3e530_ledger lin3e91_chain lin3i08_join lin3w22_mid lin3e38_sz lin3e696_last lin3e227_upper lin3e670_initial lin3e573_order lin3f27_link lin3xd0_row lin3e548_cut lin3xt7_root lin3x05_case lin3ya6_one lin3w48_c_w43_level lin3x05_three.
From Coq Require Import List Arith Lia ZArith NArith Bool.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3exk_root lin3e38_win lin3xu2_seed lin3xu2_core lin3xu2_row lin3xu2_inst lin3e108_end lin3e675_drop lin3e679_cfz lin3e672_budget lin3e594_pass lin3e93_sweep lin3e0_fastphi lin3e775_law lin3e775_law lin3e775_budget lin3e775_path lin3e775_seed lin3e775_walk lin3e775_slot lin3e775_drop lin3e776_enough lin3e777_child lin3e777_slot lin3xd0_row lin3exk_contact lin3e271_full lin3e288_reserve.
From L3 Require Import lin3r_rules lin3b2_rle lin3e9_unit lin3e8_arith lin3e9_inv lin3e11_inv lin3e34_tr lin3e221_loop lin3e223_place lin3e20_zone lin3e41_tow lin3e525_tick lin3e227_upper lin3e15_ucls lin3e570_row lin3e774_residue lin3e38_sz lin3e38_lvl.
From L3 Require Import lin3e573_order lin3e594_prefix lin3e668_law lin3e671_law lin3e259_index lin3e257_measured lin3e669_origin lin3e669_align lin3e669_entry lin3e672_lean lin3e673_free lin3e716_rear lin3e716_fields lin3e720_land lin3e786_switch lin3e786_fields lin3v09_root lin3e323_land lin3e664_solid lin3e544_head lin3e530_ledger.
From L3 Require lin3e504_hist lin3e504_class lin3e91_chain lin3e276_trail lin3e530_ledger lin3e544_head lin3e548_cut lin3e720_law lin3e722_price lin3i24_root lin3x05_guard lin3x05_one lin3x05_slot lin3xe3_root lin3exi_root lin3e42_fast lin3e767_cross.
From L3 Require Import lin3b1_jump lin3e35_hcr lin3e35_kap lin3e15_cross lin3r13_tlaw.
From L3 Require Import lin3xu2_core lin3xu2_row.
From L3 Require Import lin3xu2_root.
Import ListNotations.
Local Open Scope nat_scope.
Local Notation contact := lin3x05_guard.contact.
Local Notation AP := lin3e9_unit.AP.
Local Notation F1 := lin3f27_link.F1.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Opaque KR lin3e504_hist.due lin3xd0_row.shortScan highScan lin3e9_unit.AP.
(* the ladder over any bottom: lin3xu2_root.root_from asks its bottom for the shape secondOut k C U, but only its arrival and its rear are used *)
Definition backB (back:nat -> Z -> N -> list run -> list run) k (B:list run) : list run :=
 let P:=upperP k in let '(_,_,a,b):=slots k (rootDate k) in match a with Some g => back P (contact k) g (runsB P b B) | None => [] end.
Local Open Scope Z_scope.
Lemma rootB_from n B c back : let k:=level n in let C:=rootDate k in
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let m:=markerAt 2 C in let P:=dP d in let a:=rowIn d r C in let rs:=saved d r C m in
 (7<=k)%nat -> (C mod 2=1)%nat -> lin3xi2_seed.atRootB n B c ->
 lastPaid P a rs=contact k -> removelast (newL P a rs)=saved d r (S C) m -> intact d r (S C) m ->
 (forall g R,lin3e776_enough.enoughSlot P g -> walks P a [(gapsOf P rs++[sixGap P],Some g,None)] R [(gapsOf P (removelast (newL P a rs)),None,None)] (back P (contact k) g R)) ->
 exists dst,c -[tm]->+ dst /\ lin3xe3_root.rootAtB n (backB back k B) dst.
Proof.
 intros k C d r m P a rs K Odd (Arr & Rear & _) LP RL New Walks. pose proof (root_date k K) as F. fold C in F,Arr,Rear.
 pose proof (lin3x05_one.root_large k K) as L12. fold C in L12.
 destruct (landed_fields n C c B K F Arr Rear) as (G & a0 & b & T & (Fields & Vis & Out) & I & At).
 fold k in Vis,Out. fold C in Out. fold k d r m in I,At.
 destruct (lin3exk_root.slots_fee k C K F L12 Odd) as (g & b1 & S1 & Fee). pose proof S1 as S2. rewrite S1 in Vis. injection Vis as EG Ea Eb. subst G a0 b.
 change (upperP k) with P in Fee,At.
 pose proof (Walks g (runsB P b1 T) Fee) as Up. rewrite RL in Up. fold a in Up.
 pose proof (root_cash k C ltac:(lia)) as Cash. fold d r in Cash. unfold a in Up. rewrite Cash in Up.
 assert (At2:onRoot n (runsB P b1 T) C [(gapsOf P rs++[sixGap P],Some g,None)] c) by exact At.
 destruct (free_walk n (lin3e91_chain.Fb1R (S n)) (runsB P b1 T) C _ c _ _ (root_room' n C K F) At2 Up) as (dst & Run & End).
 exists dst. split;[exact Run|]. unfold lin3xe3_root.rootAtB. fold k C d r. rewrite (lin3x05_slot.mark_odd C Odd). fold m.
 eexists. eexists. split;[exact End|]. split;[exact New|].
 unfold backB. fold C. rewrite S2. change (upperP k) with P. rewrite <-Out. reflexivity.
Qed.
Theorem cascade_B n B c j : let k:=level n in let P:=upperP k in
 (7<=k)%nat -> (rootDate k mod 2=1)%nat -> (k+5+j<P)%nat -> contact k<=AP P -> onStrip P j (contact k) -> lin3xi2_seed.atRootB n B c ->
 exists dst,c -[tm]->+ dst /\ lin3xe3_root.rootAtB n (backB (fun P=>cascadeBack P j) k B) dst.
Proof.
 intros k P K Odd J Cap On At. pose proof (root_date k K) as F.
 destruct (lin3exk_root.short_scan k (rootDate k) K F Odd Cap) as (Scan & LP & RL & New).
 pose proof (lin3xe3_root.root_residue k (rootDate k) K F Odd) as Res.
 refine (rootB_from n B c _ K Odd At LP RL New _). intros g R Fee.
 pose proof (lin3xu2_inst.cascade_low k 3 _ _ g R j ltac:(lia) J Scan) as W. cbv zeta in W. rewrite LP in W.
 exact (W Res On Fee).
Qed.
Local Open Scope nat_scope.
Theorem rung_B n0 j f : let k:=level (S n0) in 7<=k -> rootDate k mod 2=1 -> k+5+j<upperP k -> (contact k<=AP (upperP k))%Z -> onStrip (upperP k) j (contact k) ->
 lin3ya6_parts.RootLawB n0 (lin3xv7_root.casR k j f).
Proof.
 intros k K Odd J Cap On B c At. destruct (cascade_B (S n0) B c j K Odd J Cap On At) as (mid & R1 & (R & w & On' & Kp)). fold k in On',Kp.
 assert (L:lin3xt2_site.leftAt (S n0) (backB (fun P=>cascadeBack P j) k B) mid).
 { exists R,w. split;[exact On'|]. fold k. rewrite <-(lin3x05_slot.mark_odd _ Odd). exact Kp. }
 destruct (lin3xt2_site.left_site (S n0) _ mid K L) as (dst & R2 & S2). fold k in S2. exists dst. split;[exact (progress_trans _ _ _ _ R1 R2)|].
 exact S2.
Qed.
Section Classes.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation P := (upperP k).
Local Notation X := (4^Z.of_nat (upperP k))%Z.
Local Notation A := (12*Z.of_nat (upperP k)+16+4*contact k)%Z.
Local Notation rootDirect := lin3ya6_proot.rootDirect.
Local Notation rootAgain := lin3ya6_proot.rootAgain.
Hypotheses (Kz:k=z+7) (P64:(64<=lin3e83_law.pK k)%Z).
Lemma c7 : 7<=k. Proof. clear - Kz. lia. Qed.
Theorem ladder_one_direct : C mod 4=1 -> (contact k<=AP P)%Z -> (352*X<15*A)%Z -> rootDirect n0 z.
Proof.
 intros M Cap Lo mm St. pose proof c7 as K. pose proof (lin3xv5_cover.Big n0 z Kz) as BC. pose proof (lin3xv7_cover.odd_one _ M) as O.
 assert (Ex:exists j,j<=2 /\ onStrip P j (contact k)) by (destruct (lin3xv7_cover.rung_of n0 z Kz O Cap Lo) as [(_ & Q)|(_ & Q)];[exists 0|exists 1];(split;[lia|exact Q])).
 destruct Ex as (j & J & On). destruct (lin3xv7_cover.rung_room n0 z Kz j J) as (J1 & J2). exists (lin3xv7_root.casR k j F1). split.
 - exact (lin3xv7_root.rung_walk n0 z mm j Kz P64 BC M J1 J2 Cap On (lin3ya6_proot.vis n0 z mm St)).
 - exact (rung_B n0 j F1 K O J1 Cap On).
Qed.
Theorem ladder_three_direct : C mod 4=3 -> (contact k<=AP P)%Z -> (352*X<15*A)%Z -> (150*A<=3999*X \/ 472*X<15*A)%Z -> rootDirect n0 z.
Proof.
 intros M Cap Lo W mm St. pose proof c7 as K. pose proof (lin3xv5_cover.Big n0 z Kz) as BC. pose proof (lin3xv7_cover.odd_three _ M) as O.
 destruct (lin3xv7_root.root_nums k K O) as (Rg & _ & _ & X3 & _).
 assert (Ex:exists j,j<=2 /\ onStrip P j (contact k) /\ (150*lin3e772_index.chargeAt P (lowered P j (contact k))<=3999*lin3e774_residue.scale P)%Z).
 { destruct (lin3xv7_cover.rung_of n0 z Kz O Cap Lo) as [(H & Q)|(H & Q)].
   - exists 0. split;[lia|]. split;[exact Q|]. assert (E1:lowered P 0 (contact k)=contact k) by (unfold lowered;cbn [lin3xu2_seed.raise];apply Z.sub_0_r). rewrite E1. unfold lin3e772_index.chargeAt. change (4^Z.of_nat P)%Z with (lin3e774_residue.scale P) in *. lia.
   - exists 1. split;[lia|]. split;[exact Q|]. exact (lin3xv7_three.rung_low P 1 (contact k) Rg ltac:(pose proof (proj1 Rg);lia) X3 Cap Q (le_n _)). }
 destruct Ex as (j & J & On & Wj). destruct (lin3xv7_cover.rung_room n0 z Kz j J) as (J1 & J2). exists (lin3xv7_root.casR k j FV). split.
 - exact (lin3xv7_three.rung_walk_three n0 z mm j Kz P64 BC M J1 J2 Cap On Wj (lin3ya6_proot.vis n0 z mm St)).
 - exact (rung_B n0 j FV K O J1 Cap On).
Qed.
Theorem high_direct : C mod 4=1 -> (16*X<A)%Z -> (15*A<=352*X)%Z -> rootDirect n0 z.
Proof.
 intros M Lo Hi. pose proof c7 as K. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(lia) ltac:(lia)) as X0.
 pose proof (lin3ya8_z_xv2_cover.X_big n0 z Kz) as XB. pose proof (proj1 (lin3e669_origin.bottom_ready k K)) as V. pose proof (proj1 (proj2 V)) as Reg.
 assert (Sc:dP (lin3e257_measured.lowD k 3)=P) by (symmetry;exact (lin3i08_join.root_scale k)).
 pose proof (lin3ya6_k3.contact_pos k K (lin3xv7_cover.odd_one _ M)) as X1.
 assert (Pr:lin3e773_lower.retryPrice (lin3e257_measured.lowD k 3) (contact k)).
 { split;[exact X1|]. unfold lin3e773_lower.retryBand,lin3e772_index.chargeAt. cbv zeta. rewrite Sc. right. split;lia. }
 exact (lin3ya6_proot.one_direct n0 z Kz P64 M (conj (lin3xv7_cover.odd_one _ M) Pr) (proj1 (lin3e773_lower.retry_limits _ _ Reg Pr)) ltac:(lia)).
Qed.
Theorem edge_again : C mod 4=3 -> (4*contact k<=23*X)%Z -> rootAgain n0 z.
Proof.
 intros M H mm St. pose proof c7 as K. pose proof (lin3xv5_cover.Big n0 z Kz) as BC. destruct (lin3xv7_root.root_nums k K (lin3xv7_cover.odd_three _ M)) as (Rg & _ & _ & X3 & X0).
 pose proof (proj1 Rg) as B.
 assert (Hl:(15*A<=352*X)%Z) by (pose proof (lin3xv7_cover.small_level P B) as Sm;lia).
 pose proof (lin3ya6_k3.three_price k K M Hl) as Pr.
 exists (lin3ya8_z_xt2_prod.ofOld n0 (lin3xs4_roots.occR n0 FE)). split;[reflexivity|]. split.
 - exact (lin3xv7_slot.three_walk n0 z mm Kz P64 BC M (proj2 (proj2 Pr)) Hl (lin3ya6_proot.vis n0 z mm St)).
 - apply (lin3ya6_parts.occ_three23_B n0 K M Pr). cbv zeta.
   change (lin3e573_order.valueAt (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) C (lin3e259_index.markerAt 2 C)) with (contact k).
   assert (E4:exists y,(X=16*y)%Z) by (exists (4^Z.of_nat (P-2))%Z;replace (Z.of_nat P) with (2+Z.of_nat (P-2))%Z by lia;apply Z.pow_add_r;lia).
   destruct E4 as (y & Ey). set (Y:=X) in *. assert (D:(4*contact k+4<=23*Y)%Z) by lia.
   pose proof (Z.mul_le_mono_nonneg_l _ _ (256*Y) ltac:(lia) D) as D2. replace (256*Y*(4*contact k+4))%Z with (1024*Y*contact k+1024*Y)%Z in D2 by ring. replace (256*Y*(23*Y))%Z with (5888*(Y*Y))%Z in D2 by ring. lia.
Qed.
Definition ROOTGAP : Prop := lin3xv2_cover.GAP_mid_one k \/ lin3xv7_cover.GAP_occ_three4 k \/ lin3xv2_cover.GAP_miss_odd k \/ lin3xv2_cover.GAP_miss_even k.
Theorem root_classes : rootDirect n0 z \/ (C mod 4=3 /\ (4*contact k<=23*X)%Z /\ rootAgain n0 z) \/ ROOTGAP.
Proof.
 pose proof c7 as K. pose proof (lin3ya8_z_xv2_cover.X_big n0 z Kz) as XB. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(lia) ltac:(lia)) as X0. unfold ROOTGAP.
 destruct (lin3xv2_cover.first_dec k C) as [F|NF];[left;exact (lin3ya6_proot.first_direct n0 z Kz P64 F)|].
 assert (Fu:lin3e696_last.rootFull k C <-> (lin3e227_upper.tollL P<=contact k)%Z) by (unfold lin3e696_last.rootFull,contact;cbv zeta;rewrite lin3i08_join.root_scale;reflexivity).
 destruct (Z_le_gt_dec (lin3e227_upper.tollL P) (contact k)) as [T|T];[left;exact (lin3ya6_proot.extra_direct n0 z Kz P64 NF (proj2 Fu T))|].
 destruct (Nat.eq_dec (C mod 2) 0) as [Ev|Od].
 - destruct (Z_le_gt_dec (contact k) (AP P)) as [XA|XA];[left;exact (lin3ya6_proot.void_direct n0 z Kz P64 (conj Ev XA))|].
   destruct (Z_le_gt_dec (100*contact k) (1066*X)) as [B|B];[left;apply (lin3ya6_proot.even_direct n0 z Kz P64 Ev);split;[split;lia|exact B]|].
   do 5 right. split;[exact Ev|split;lia].
 - assert (O:C mod 2=1) by (pose proof (Nat.mod_upper_bound C 2 ltac:(lia));lia).
   destruct (Z_le_gt_dec (contact k) (AP P)) as [XA|XA];[|do 4 right;left;split;[exact O|split;lia]].
   destruct (lin3ya8_z_xv2_cover.odd_mod4 n0 z Kz O) as [M|M].
   + destruct (Z_le_gt_dec (15*A) (352*X)) as [H|H];[|left;exact (ladder_one_direct M XA ltac:(lia))].
     destruct (Z_le_gt_dec A (16*X)) as [A16|A16];[|left;exact (high_direct M ltac:(lia) H)].
     destruct (lin3xt7_root.occ_tri k O ltac:(unfold lin3e772_index.chargeAt;cbv zeta;rewrite lin3i08_join.root_scale;exact A16)) as [L|[Mi|H1]].
     * destruct (lin3x05_case.case_one k K M L) as (Cs & X4). left. exact (lin3ya6_proot.one_direct n0 z Kz P64 M (lin3ya6_one.low_high k K L) (lin3x05_guard.case_cap k K Cs) ltac:(lia)).
     * do 2 right. left. split;[exact M|]. unfold lin3w22_mid.midBand,lin3e774_residue.middle,lin3e774_residue.scale,lin3e772_index.chargeAt in Mi. rewrite lin3i08_join.root_scale in Mi. exact Mi.
     * destruct (lin3w48_c_w43_level.high_facts k K M H1) as (Pr & XA' & X4). left. exact (lin3ya6_proot.one_direct n0 z Kz P64 M Pr XA' ltac:(lia)).
   + destruct (Z_le_gt_dec (4*contact k) (23*X)) as [H0|H0];[right;left;exact (conj M (conj H0 (edge_again M H0)))|].
     destruct (Z_le_gt_dec (15*A) (352*X)) as [H|H];[do 3 right;left;split;[exact M|left;split;[lia|exact H]]|].
     destruct (Z_le_gt_dec (150*A) (3999*X)) as [H1|H1];[left;exact (ladder_three_direct M XA ltac:(lia) (or_introl H1))|].
     destruct (Z_le_gt_dec (15*A) (472*X)) as [H2|H2];[do 3 right;left;split;[exact M|right;split;[lia|exact H2]]|].
     left. exact (ladder_three_direct M XA ltac:(lia) (or_intror (Z.gt_lt _ _ H2))).
Qed.
End Classes.
