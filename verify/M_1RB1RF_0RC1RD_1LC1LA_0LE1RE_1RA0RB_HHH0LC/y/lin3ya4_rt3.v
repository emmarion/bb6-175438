(* lin3ya4_rt3 (stage lin3ya4): WHICH ROOTS ARE lin3ya4_rt1.RootAny (a sweep, a law and a reading over ANY bottom).
   miss_anyB : lin3ya4_fl2.miss_all with the law over any bottom (lin3ya6_parts.RootLawB; laws of lin3ya6_miss, lin3ya6_miss9, lin3ya6_parts).
   any_first (First root, seed gap), any_miss (AP < contact < toll), any_one (C = 1 mod 4, contact <= AP, EVERY band: merge with contact <= 6 X, middle band included, and the ladder), any_three (C = 3 mod 4, contact <= AP, 352 X < 15 A).
   edge8 : the root at C = 3 mod 4 with 15 A <= 352 X (it walks row two once more): lin3ya4_occ0.edge_law without its cap 4 contact <= 23 X.
   No level cap; no level, no step bound; not a statement that the machine never halts. *)
From L3 Require lin3xx3_fit lin3xx3_deep lin3xx3_fall lin3xx3_cover lin3xx1_exact lin3xx4_even lin3xv5_cover lin3ya4_miss2.
From L3 Require lin3xv7_three lin3xv9_high.
From L3 Require lin3ya8_z_xt2_prod lin3xs6_z_e714_reserve lin3xs6_z_f10_guard lin3ya8_z_xu3_core lin3xu3_core.
From L3 Require lin3xt2_prod lin3x05_guard lin3x05_one lin3e720_land lin3e786_switch lin3e504_hist.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone lin3e35_kap lin3e41_tow lin3e221_loop lin3e223_place lin3e227_upper lin3e525_tick lin3e573_order lin3e659_bound lin3e671_law lin3e699_guard lin3e714_train.
From L3 Require Import lin3b1_jump lin3e35_hcr lin3e9_inv lin3e573_order lin3e668_law lin3e259_index lin3e257_measured lin3e227_upper lin3xv7_num.
From L3 Require Import lin3e774_residue lin3e775_walk lin3xu2_core lin3xu2_row lin3xu2_seed.
From L3 Require lin3xv7_root lin3e42_fast.
From L3 Require lin3e17_law lin3e716_rear lin3exi_bottom.
From L3 Require lin3xv9_fall lin3xv9_cover lin3xt2_even lin3e38_sz lin3e93_sweep lin3e735_fee lin3ya4_miss0.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lastTurn valueAt wideMarker lin3e93_sweep.p4 lin3e111_marg.BQ lin3e720_land.slots tollL AP KR lin3e786_switch.secondOut lin3e735_fee.middleFee LpN lin3e504_hist.due lin3xt2_walk.leanRearG lin3e716_rear.fall upperP.
Local Notation contact := lin3x05_guard.contact.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation low k := (lin3e257_measured.lowD k 3).
Local Notation slots := lin3e720_land.slots.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation margin := lin3xs6_z_e714_reserve.margin.
Local Notation rOK := lin3xs6_z_f10_guard.rOK.
Local Notation StepX := lin3xu3_core.StepX.
Local Notation frontX := lin3ya8_z_xu3_core.frontX.
Local Notation rN := lin3e105_skel.rN.
Local Notation fitF := lin3xx3_fit.fitF.
Local Notation readX := lin3ya4_miss2.readX.
Local Notation digit := lin3ya4_miss2.digit.
Local Notation growT := lin3ya4_miss2.growT.
Local Notation growV := lin3ya4_miss2.growV.
Local Notation endRes := lin3exi_bottom.endRes.
From L3 Require lin3ya4_fl2 lin3ya6_miss lin3ya6_miss9 lin3ya6_parts.
Section All.
Variables (n0 z:nat).
Local Notation k := (level (S n0)).
Local Notation C := (rootDate k).
Local Notation P := (upperP k).
Hypotheses (Kz:k=z+7) (P64:(64<=lin3e83_law.pK k)%Z).
Theorem miss_anyB x mg : x<=1 -> rOK mg -> rOK (mg+1) -> lin3ya4_miss0.missing k ->
 exists B f gr,lin3ya6_parts.RootLawB n0 (lin3xt2_prod.mkG (S C) (mk2 C) B f) /\ P+3<=gr<=4*P+13 /\ readX x mg k B f gr.
Proof.
 intros X01 R0 R1 Ms. pose proof (lin3xv5_cover.K7 n0 z Kz) as K. pose proof (lin3xv5_cover.Big n0 z Kz) as BC. destruct (lin3xv9_cover.half_room n0 z Kz) as (Hr & B9).
 pose proof (lin3xx3_cover.floor_ok k K B9) as Fo. destruct (lin3xx3_cover.room_ok k K BC) as (Rm & Uf).
 assert (Hf:k+5<lin3xx3_cover.ff k) by (unfold lin3xx3_cover.ff;lia).
 pose proof (lin3xx3_cover.below_empty n0 z Kz) as Bl. pose proof (lin3xx3_cover.above_exact_case n0 z Kz) as Ab. pose proof (lin3xx3_cover.toll_empty n0 z Kz) as Te.
 set (f:=lin3xx3_cover.ff k) in *.
 assert (H2f:2*f<=P) by (destruct Fo as (_ & _ & F2 & _);pose proof (Nat.div_mod_eq P 2);lia).
 pose proof (lin3e42_fast.regA_PL k 1 ltac:(lia)) as (Rg & _). change (lin3e38_lvl.PL k 1) with P in Rg.
 pose proof (lin3e38_sz.AP_R P Rg) as AE. pose proof (lin3e38_sz.L_A P Rg) as LA. pose proof (lin3e38_sz.n_A P Rg) as NA. pose proof (lin3e38_sz.A_big P Rg) as Bg. change (4^Z.of_nat P)%Z with (scale P) in *.
 pose proof Ms as Pr. unfold lin3ya4_miss0.missing in Pr.
 destruct (Nat.eq_dec (C mod 2) 1) as [Odd|Ev].
 2:{ assert (Ev0:C mod 2=0) by (pose proof (Nat.mod_upper_bound C 2 ltac:(lia));lia).
     destruct (Z_le_gt_dec (contact k+8*Z.of_N (LpN f)) (tollL P)) as [H|H].
     - exists (lin3xt2_even.leanB k),(lin3xt2_even.evenFront k),(growV x k). split;[exact (lin3ya6_parts.even_B n0 K Ev0 Ms)|]. split.
       + unfold lin3ya4_miss2.growV. destruct (snd _);lia.
       + exact (lin3ya4_fl2.even_any x k f mg X01 K Fo R0 R1 Ev0 Ms H).
     - exfalso. pose proof (lin3e17_law.LpN_Z f) as Lf. fold (scale (S f)) in Lf. rewrite scaleS in Lf.
       assert (Vm:(2^(8*(Z.of_nat C-1))<=2^(8*Z.of_nat C))%Z) by (apply Z.pow_le_mono_r;lia). pose proof (scale_pos f) as F0.
       pose proof (lin3xx4_even.contact_not_toll_even k (8*Z.of_N (LpN f)) K Ev0 ltac:(lia) ltac:(lia) ltac:(change (lin3e223_place.upperP k) with P;lia)) as Nt.
       change (lin3e223_place.upperP k) with P in Nt. clear - Nt H. lia. }
 destruct (lin3xv7_root.root_nums k K Odd) as (_ & _ & M4 & X3 & X0).
 assert (Gt:P+3<=growT x k<=4*P+13) by (unfold lin3ya4_miss2.growT;destruct (rootDate k mod 4=?1);lia).
 destruct (Z_le_gt_dec (contact k) (9*scale P)) as [H9|H9].
 2:{ destruct (Z_le_gt_dec (contact k+8*Z.of_N (LpN f)) (tollL P)) as [H|H];[|exfalso;exact (Te Odd (proj2 Pr) H)].
     assert (La:lin3xx3_fall.leanAt k f) by (split;[pose proof (scale_pos P);lia|exact H]).
     exists (lin3xv9_fall.leanB k),(lin3xv9_fall.exitF k),(growT x k). split;[exact (lin3ya6_miss9.lean_B9 n0 f _ K Odd La)|]. split;[exact Gt|exact (lin3ya4_fl2.read_lean x k f mg X01 K Fo R0 R1 Odd La)]. }
 destruct (Z_le_gt_dec (15*lin3e772_index.chargeAt P (contact k)) (512*scale P)) as [H|H].
 - destruct (Z_le_gt_dec (15*lin3e772_index.chargeAt P (contact k)*scale (P-f)) (512*scale P*scale (P-f)-40*scale P)) as [Hs|Hs];[|exfalso;exact (Bl Odd H Hs)].
   pose proof (lin3xv9_high.past_slot k K Odd Pr H9) as Ps. assert (E:S (S (P-f-1))=S (P-f)) by lia.
   assert (Hx:exists i,i<=P-f-1 /\ onStrip P (S i) (contact k)).
   { apply lin3xv9_cover.strip_find.
     - pose proof (raise_closed 1 P ltac:(lia)) as Q1. replace (S P-1) with P in Q1 by lia. rewrite scaleS in Q1. unfold lin3e775_seed.lowStart,lin3e772_index.chargeAt. lia.
     - rewrite E. pose proof (raise_closed (S (P-f)) P ltac:(lia)) as Q1. rewrite scaleS in Q1. replace (S P-S (P-f)) with (P-(P-f)) in Q1 by lia.
       assert (Sc:(scale (P-(P-f))*scale (P-f)=scale P)%Z) by (rewrite <-scale_add;f_equal;lia). pose proof (scale_pos (P-f)) as Q.
       apply (Z.mul_le_mono_pos_r _ _ (scale (P-f)) Q).
       assert (Q2:(15*raise P (S (P-f))*scale (P-f)=160*(scale P*scale (P-f))-40*scale P)%Z).
       { replace (15*raise P (S (P-f)))%Z with (5*(3*raise P (S (P-f))))%Z by ring. rewrite Q1. replace (5*(8*(4*scale P-scale (P-(P-f))))*scale (P-f))%Z with (160*(scale P*scale (P-f))-40*(scale (P-(P-f))*scale (P-f)))%Z by ring. rewrite Sc. reflexivity. }
       unfold lin3e775_seed.lowStart. lia. }
   destruct Hx as (i & I & On). assert (J1:k+5+S i<P) by lia. assert (J2:S i+f<=P) by lia.
   destruct (lin3xv9_fall.odd_cases _ Odd) as [M|M].
   + exists (lin3xv9_high.highB k i),F1,(2*P+6+x). split;[exact (lin3ya6_miss.high_B n0 i F1 K Odd J1 Ps On)|]. split;[lia|exact (lin3ya4_fl2.strip_one x k f mg X01 K Fo R0 R1 i M J1 J2 Ps On)].
   + exists (lin3xv9_high.highB k i),FV,(4*P+13). split;[exact (lin3ya6_miss.high_B n0 i FV K Odd J1 Ps On)|]. split;[lia|exact (lin3ya4_fl2.strip_three x k f mg X01 K Fo R0 R1 i M J1 J2 Ps On)].
 - assert (J:k+5+(P-f)<P) by lia.
   assert (Dc:lin3xx3_deep.deepFall P f (contact k) \/ ~lin3xx3_deep.deepFall P f (contact k)).
   { unfold lin3xx3_deep.deepFall. destruct (cascadeH P (P-f-1) (contact k)) as [ws [[[q n] T] v]]. destruct (Z_le_dec (T+8*Z.of_N (LpN q)+6+scale f) 0) as [Y|Y];[left|right];exact Y. }
   destruct Dc as [Dy|Dn];[|exfalso;exact (lin3xx1_exact.exact_empty k K Odd (proj2 (proj2 (Ab Odd Pr H9 H Dn))))].
   assert (Fa:lin3xx3_fall.fallAt k f) by (split;[split;[exact Pr|split;[exact H9|lia]]|exact Dy]).
   exists (lin3xx3_fall.fallB k f),(lin3xv9_fall.exitF k),(growT x k). split;[exact (lin3ya6_miss9.fall_B9 n0 f _ Fo K Odd J Fa)|]. split;[exact Gt|exact (lin3ya4_fl2.read_fall x k f mg X01 K Fo R0 R1 Odd J Fa)].
Qed.
End All.
From L3 Require lin3ya4_rt0 lin3ya4_rt1 lin3ya4_car3 lin3ya4_occ0 lin3ya4_occ1 lin3ya4_rear0 lin3xs4_roots lin3xv7_cover lin3xw8_cover lin3xw8b_num lin3xx1_cover lin3ya6_k3 lin3ya6_class lin3ya6_again lin3ya6_midroot lin3xx6_cover lin3x05_merge lin3e774_residue lin3e773_lower lin3e695_law lin3f18_sweep lin3x05_slot lin3xi2_seed lin3xs6_z_i06_rear lin3xs4_product.
Section Any.
Variables (n0 z:nat).
Local Notation k := (level (S n0)).
Local Notation C := (rootDate k).
Local Notation P := (upperP k).
Local Notation X := (4^Z.of_nat P)%Z.
Local Notation A := (12*Z.of_nat P+16+4*contact k)%Z.
Local Notation RootAny := (lin3ya4_rt1.RootAny n0).
Hypotheses (Kz:k=z+7) (Pk:(64<=lin3e83_law.pK k)%Z) (C12:12<=C).
Lemma k7r : 7<=k. Proof. clear -Kz. lia. Qed.
Lemma read_any B f gr : P+3<=gr<=4*P+13 -> readX 0 19 k B f gr -> lin3ya4_rt1.readU B f k (P+3) (4*P+13).
Proof.
 intros Gr Rd U y e Y Lim Fr. destruct (Rd y e ltac:(lia) ltac:(lia) (or_introl Fr)) as (o & l & e' & Run & Mg & D).
 exists o,l,e',(y+gr). split;[exact Run|]. split;[|split;[lia|exact (D _)]].
 unfold lin3xs6_z_f27_link.frontAt. replace (lin3f27_link.fH f) with (digit f 0) by (destruct f;reflexivity).
 exact (lin3xs6_z_i06_rear.margin_mono 20 21 _ _ _ _ _ _ ltac:(lia) (lin3f27_link.p4_nonneg _) Mg).
Qed.
Lemma any_next B f gr : lin3ya4_rear0.RootSweep k (S C) (mk2 C) -> lin3ya6_parts.RootLawB n0 (lin3xt2_prod.mkG (S C) (mk2 C) B f) -> P+3<=gr<=4*P+13 -> readX 0 19 k B f gr -> RootAny (S C) B f (P+3).
Proof. intros Sw L Gr Rd. split;[right;split;reflexivity|]. split;[exact Sw|]. split;[exact L|exact (read_any B f gr Gr Rd)]. Qed.
Theorem any_first : lin3e695_law.rootFirst k C -> lin3f18_sweep.seedGap k -> exists f,RootAny C (lin3xi2_seed.bottomB k) f 0.
Proof.
 intros First Sg. pose proof k7r as K. destruct (lin3ya4_car3.first_read k K C12) as (f & Bot). exists f. split;[left;split;reflexivity|]. split;[exact (lin3ya4_car3.sweep_first k K Pk First Sg)|]. split.
 - intros B c At. destruct (proj2 (lin3xs4_roots.first_law n0 z Kz f First) B c At) as (edge & Go & Site). exists edge. split;[exact Go|].
   unfold lin3xs4_product.rearOf,lin3xs4_product.baseOf,lin3xs4_roots.firstR in Site. cbn [lin3xs4_product.rU lin3xs4_product.rH lin3xs4_product.rPay lin3xs4_product.rSv] in Site. rewrite <-lin3ya4_car3.bottom_slot in Site. exact Site.
 - intros U y e Y Lim Fr. destruct (Bot U y e Y Lim Fr) as (o & l & e' & y' & R & M & W & D). exists o,l,e',y'. split;[exact R|]. split;[exact M|]. split;[lia|exact D].
Qed.
Lemma r19 : rOK 19 /\ rOK (19+1). Proof. unfold lin3xs6_z_f10_guard.rOK. lia. Qed.
Theorem any_miss : lin3ya4_miss0.missing k -> exists B f,RootAny (S C) B f (P+3).
Proof.
 intro Ms. pose proof k7r as K. destruct (miss_anyB n0 z Kz 0 19 ltac:(clear;lia) (proj1 r19) (proj2 r19) Ms) as (B & f & gr & L & Gr & Rd). exists B,f. exact (any_next B f gr (lin3ya4_miss0.sweep_left k K Pk Ms) L Gr Rd).
Qed.
(* the merge root *)
Lemma occ_form f B : C mod 2=1 -> lin3ya6_parts.RootLawB n0 (lin3ya8_z_xt2_prod.ofOld n0 (lin3xs4_roots.occR n0 f)) -> B=lin3ya4_occ0.edgeB k -> lin3ya6_parts.RootLawB n0 (lin3xt2_prod.mkG (S C) (mk2 C) B f).
Proof.
 intros Od L -> U c At. destruct (L U c At) as (dst & R & S1). exists dst. split;[exact R|]. revert S1.
 unfold lin3ya8_z_xt2_prod.rearG,lin3ya8_z_xt2_prod.ofOld,lin3xs4_roots.occR. cbn [lin3xt2_prod.gU lin3xt2_prod.gH lin3xt2_prod.gB lin3xs4_product.rU lin3xs4_product.rH lin3xs4_product.rF].
 rewrite (lin3x05_slot.mark_odd _ Od). exact (fun S=>S).
Qed.
Theorem any_one : C mod 4=1 -> (contact k<=AP P)%Z -> exists B f,RootAny (S C) B f (P+3).
Proof.
 intros M Cap. pose proof k7r as K. pose proof (lin3xv7_cover.odd_one _ M) as Od. pose proof (lin3ya4_occ0.sweep_occ k K Pk Od Cap) as Sw.
 pose proof (Z.pow_nonneg 4 (Z.of_nat P) ltac:(lia)) as X0.
 destruct (Z_le_gt_dec (15*A) (352*X)) as [H|H].
 - assert (X6:(contact k<=6*X)%Z) by lia.
   assert (L:lin3ya6_parts.RootLawB n0 (lin3ya8_z_xt2_prod.ofOld n0 (lin3xs4_roots.occR n0 F1))).
   { assert (Sc:lin3e41_tow.dP (lin3e257_measured.lowD k 3)=P) by (symmetry;exact (lin3i08_join.root_scale k)).
     pose proof (lin3ya6_k3.contact_pos k K Od) as X1.
     assert (Hc:(15*A<=112*X \/ 112*X<15*A /\ A<8*X+3*Z.of_nat P+12 \/ 8*X+3*Z.of_nat P+12<=A)%Z) by lia.
     destruct Hc as [Q|[Q|Q]].
     - apply (lin3ya6_parts.occ_one_B n0 K M). split;[exact Od|]. split;[exact X1|]. unfold lin3e773_lower.retryBand,lin3e772_index.chargeAt. cbv zeta. rewrite Sc. left. exact Q.
     - apply (lin3ya6_midroot.mid_one_B n0 K M). apply (lin3x05_merge.middle_root k K Od). unfold lin3e774_residue.middle,lin3e774_residue.scale,lin3e772_index.chargeAt. rewrite Sc. exact Q.
     - apply (lin3ya6_parts.occ_one_B n0 K M). split;[exact Od|]. split;[exact X1|]. unfold lin3e773_lower.retryBand,lin3e772_index.chargeAt. cbv zeta. rewrite Sc. right. exact (conj Q H). }
   exists (lin3ya4_occ0.edgeB k),F1. split;[right;split;reflexivity|]. split;[exact Sw|]. split;[exact (occ_form F1 _ Od L eq_refl)|].
   intros U y e Y Lim Fr. destruct (lin3ya4_rt0.occ_bottomU k U y e K C12 M X6 Y ltac:(lia) Fr) as (o & l & e' & R & Mg & D). exists o,l,e',(y+2*P+6). split;[exact R|]. split;[exact Mg|]. split;[lia|exact D].
 - assert (Ex:exists j,j<=2 /\ onStrip P j (contact k)) by (destruct (lin3xv7_cover.rung_of n0 z Kz Od Cap ltac:(lia)) as [(_ & O)|(_ & O)];[exists 0|exists 1];(split;[lia|exact O])).
   destruct Ex as (j & J & On). destruct (lin3xv7_cover.rung_room n0 z Kz j J) as (J1 & J2). exists (lin3xv7_root.casB k j),F1.
   exact (any_next _ _ (2*P+6+0) Sw (lin3ya6_class.rung_B n0 j F1 K Od J1 Cap On) ltac:(lia) (lin3ya4_occ1.rung_one 0 k 19 ltac:(lia) K (proj1 r19) (proj2 r19) Cap j M J1 J2 On)).
Qed.
Theorem any_three : C mod 4=3 -> (contact k<=AP P)%Z -> (352*X<15*A)%Z -> exists B f,RootAny (S C) B f (P+3).
Proof.
 intros M Cap Lo. pose proof k7r as K. pose proof (lin3xv7_cover.odd_three _ M) as Odd. pose proof (Z.pow_nonneg 4 (Z.of_nat P) ltac:(lia)) as X0.
 pose proof (lin3ya4_occ0.sweep_occ k K Pk Odd Cap) as Sw. destruct (lin3xv7_root.root_nums k K Odd) as (Rg & _ & _ & X3 & _). pose proof (proj1 Rg) as Big. destruct r19 as (R0 & R1).
 assert (Go:forall j,j<=2 -> onStrip P j (contact k) -> readX 0 19 k (lin3xv7_root.casB k j) FV (4*P+13) -> exists B f,RootAny (S C) B f (P+3)).
 { intros j J On Rd. destruct (lin3xv7_cover.rung_room n0 z Kz j J) as (J1 & _). exists (lin3xv7_root.casB k j),FV. exact (any_next _ _ (4*P+13) Sw (lin3ya6_class.rung_B n0 j FV K Odd J1 Cap On) ltac:(lia) Rd). }
 destruct (lin3xv7_cover.rung_of n0 z Kz Odd Cap ltac:(lia)) as [(Hi & On)|(Hi & On)].
 - destruct (lin3xv7_cover.rung_room n0 z Kz 0 ltac:(lia)) as (J1 & J2).
   destruct (Z_le_gt_dec (150*A) (3999*X)) as [H3|H3].
   + assert (W:(150*lin3e772_index.chargeAt P (lin3xu2_core.lowered P 0 (contact k))<=3999*scale P)%Z).
     { assert (E1:lin3xu2_core.lowered P 0 (contact k)=contact k) by (unfold lin3xu2_core.lowered;cbn [lin3xu2_seed.raise];apply Z.sub_0_r). rewrite E1. unfold lin3e772_index.chargeAt. change X with (scale P) in *. lia. }
     exact (Go 0 ltac:(lia) On (lin3ya4_occ1.rung_three 0 k 19 ltac:(lia) K R0 R1 Cap 0 M J1 J2 On W)).
   + destruct (lin3xw8_cover.rest_facts k K M ltac:(lia) Cap On) as (L & Ne & Res & Up).
     destruct (lin3xw8b_num.pick7 P _ L Ne Res Up) as [T|[R|R]].
     * exfalso. apply (lin3xx1_cover.cell_thin7_empty k K). split;[exact M|]. split;[split;[lia|exact Hi]|exact T].
     * exact (Go 0 ltac:(lia) On (lin3ya4_occ1.cell_room 0 k 19 ltac:(lia) K R0 R1 Cap M ltac:(lia) On R)).
     * exact (Go 0 ltac:(lia) On (lin3ya4_occ1.cell_take 0 k 19 ltac:(lia) K R0 R1 Cap M ltac:(lia) On R)).
 - destruct (lin3xv7_cover.rung_room n0 z Kz 1 ltac:(lia)) as (J1 & J2).
   exact (Go 1 ltac:(lia) On (lin3ya4_occ1.rung_three 0 k 19 ltac:(lia) K R0 R1 Cap 1 M J1 J2 On (lin3xv7_three.rung_low P 1 (contact k) Rg ltac:(lia) X3 Cap On (le_n _)))).
Qed.
(* the root that walks row two once more *)
Theorem edge8 : C mod 4=3 -> (15*A<=352*X)%Z -> (contact k<=AP P)%Z /\ (0<=contact k)%Z /\ (contact k mod 4=3)%Z /\
 lin3ya6_parts.RootLawAgain n0 (lin3ya8_z_xt2_prod.ofOld n0 (lin3xs4_roots.occR n0 lin3f27_link.FE)) /\
 lin3ya8_z_xt2_prod.RootLawG n0 (S C) (lin3xt2_prod.mkG (S C) (mk2 C) (lin3ya4_occ0.edgeB k) lin3f27_link.FE).
Proof.
 intros M Hl. pose proof k7r as K. pose proof (lin3xv7_cover.odd_three _ M) as Odd. destruct (lin3xv7_root.root_nums k K Odd) as (_ & _ & _ & X3 & X0).
 pose proof (proj2 (proj2 (lin3ya6_k3.three_price k K M Hl))) as XA. change (contact k<=AP (lin3e41_tow.dP (lin3e257_measured.lowD k 3)))%Z in XA. rewrite lin3i08_join.root_scale in XA.
 pose proof (lin3xx6_cover.occ_threeE_B n0 K M Hl) as L. split;[exact XA|]. split;[exact X0|]. split;[exact X3|]. split;[exact L|].
 intros U1 c At. destruct (L _ _ c (lin3ya6_again.any_again k U1 K M (lin3x05_one.root_large k K)) (lin3ya6_parts.root_bare n0 U1 c At)) as (dst & R & S1). exists dst. split;[exact R|].
 revert S1. unfold lin3ya8_z_xt2_prod.rearG,lin3ya8_z_xt2_prod.ofOld,lin3xs4_roots.occR. cbn [lin3xt2_prod.gU lin3xt2_prod.gH lin3xt2_prod.gB lin3xs4_product.rU lin3xs4_product.rH lin3xs4_product.rF].
 rewrite (lin3x05_slot.mark_odd _ Odd). exact (fun X=>X).
Qed.
End Any.
