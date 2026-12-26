(* lin3ya6_parts (stage lin3ya6): THE PRODUCT WITH ROOT AND ROWS AS INDEPENDENT ARGUMENTS, statement level (no boolean, no table, no level cap).
   The old interface (lin3xt2_prod.RootLawG Cr R + SecondLaw/TailLaw) states the root law from lin3e786_fields.atRoot, whose bottom is what an ORDINARY row two
   leaves (secondOut k Cr U) and whose third part asks for a base when row two is paid.  So a root law and a list of rows are coupled through Cr and row two.
   Here the meeting point is lin3xi2_seed.atRootB n B c: the machine has arrived at the root with ANY bottom B.
     RootLawB R  : for every bottom B, from atRootB n B c the machine reaches the stop site with the rear rearG R B.      (a statement about the root alone)
     EntryB ws   : from the level's entry the machine reaches atRootB n (rowsRuns ws X) c, with topOK X.                     (a statement about the rows alone)
   product_B: StopOK x WalkG x RootLawB x EntryB x RowsOK gives the level step.  Any stop, any root, any rows: a new root law is one RootLawB lemma, a new row shape one EntryB lemma.
   Instances (this file): old rows (SecondLaw at Cr = rootDate, TailLaw) are an EntryB; the bare row two at 0 mod 4 (lin3xu0_arr.entry_bare) is an EntryB;
   the missing root at an even date (lin3ya6_even) and the occupied root at C = 1 mod 4 (lin3ya6_one) are RootLawB; every RootLawB gives the old RootLawG at Cr = rootDate.
   The occupied root at C = 3 mod 4 walks through row two once more (lin3ya6_three.again): product_again. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e257_measured lin3e573_order lin3e504_hist lin3e259_index lin3e223_place lin3x05_three lin3x05_guard lin3w43_root lin3xt2_root lin3xt2_prod lin3ya8_z_xt2_prod lin3ya8_z_xt2_even lin3ya3_z_xs4_product lin3ya3_z_xs4_stop lin3ya3_z_xs4_parts lin3xs4_parts lin3xs4_stop lin3xs4_roots lin3xs4_product lin3xi2_seed lin3e786_fields lin3e786_switch lin3e786_test lin3i22_rear lin3v05_end lin3f27_fold lin3f34_rows lin3xt2_even lin3xt2_site lin3ya6_one lin3ya6_even lin3ya6_three lin3ya6_three23 lin3e729_slots lin3e716_fields lin3e720_land lin3x05_slot.
From Coq Require Import List Arith Lia ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e699_guard lin3e41_tow.
Import ListNotations.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation siteR := lin3xs4_stop.siteR.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation rearG := lin3ya8_z_xt2_prod.rearG.
Local Notation WalkG := lin3ya8_z_xt2_prod.WalkG.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation Wk := lin3v05_end.Wk.
Section Parts.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
(* the root part, alone *)
Definition RootLawB (R:lin3xt2_prod.rootG) : Prop :=
 forall B c,lin3xi2_seed.atRootB n B c -> exists dst,c -[tm]->+ dst /\ siteR n (rearG n0 R B) dst.
(* the rows part, alone *)
Definition EntryB (ws:list lin3f27_fold.rowD) : Prop := forall src:Q*tape,c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 exists c X,src -[tm]->+ c /\ lin3ya3_z_xs4_product.topOK n0 z X /\ lin3xi2_seed.atRootB n (rowsRuns ws X) c.
Theorem product_B mm R ws : k=z+7 -> lin3ya3_z_xs4_stop.StopOK n z mm -> WalkG n0 mm R -> RootLawB R -> EntryB ws -> lin3ya3_z_xs4_product.RowsOK n0 z (lin3xt2_prod.gF R) ws ->
 forall src:Q*tape,c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src -> exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros Kz St W L E Rw. apply (lin3ya8_z_xt2_prod.product_levelG n0 z mm R ws Kz St W);[|exact Rw].
 intros src Start Nx. destruct (E src Start Nx) as (c & X & R1 & Top & At). destruct (L _ c At) as (dst & R2 & Site).
 exists dst,X. split;[exact (progress_trans _ _ _ _ R1 R2)|exact (conj Top Site)].
Qed.
(* the old arrival is a bare one with the bottom of an ordinary row two *)
Lemma root_bare U c : lin3e786_fields.atRoot n U c -> lin3xi2_seed.atRootB n (lin3e786_switch.secondOut k (rootDate k) U) c.
Proof. intros (A & B & _). exact (conj A (conj B Logic.I)). Qed.
(* every root part of the new form is one of the old form, at Cr = rootDate *)
Theorem law_old R : RootLawB R -> lin3ya8_z_xt2_prod.RootLawG n0 (rootDate k) R.
Proof. intros L U c At. exact (L _ c (root_bare U c At)). Qed.
(* old rows: row two by SecondLaw at the root date, the rest by TailLaw *)
Theorem rows_old w2 tl : k=z+7 -> 1<=z -> lin3xs4_parts.SecondLaw n0 (rootDate k) w2 -> lin3xs4_parts.TailLaw n0 z tl -> EntryB (w2::tl).
Proof.
 intros Kz Z1 (S2 & Sl) Tl src Start Nx.
 destruct (lin3ya3_z_xs4_parts.to_two n0 z Kz Z1 ltac:(lia) tl Tl src Nx) as (mid & X & R1 & Top & Bt).
 destruct (lin3e786_fields.to_root n _ mid ltac:(clear - Kz;lia) (proj1 (lin3e786_test.second_decides k ltac:(clear - Kz;lia)) S2) Bt) as (c & R2 & At).
 exists c,X. split;[exact (progress_trans _ _ _ _ R1 R2)|]. split;[exact Top|].
 pose proof (root_bare _ c At) as A. rewrite Sl in A. exact A.
Qed.
(* INSTANCE: the missing root at an even date, any rows *)
Theorem even_B : 7<=k -> rootDate k mod 2=0 -> lin3xt2_root.missE k -> RootLawB (lin3xt2_even.evenR k).
Proof. intros K Ev Pr B c At. exact (lin3ya6_even.even_law n B c K Ev Pr At). Qed.
(* INSTANCE: the occupied root at C = 1 mod 4 (lin3w43_root.highPrice: the low band lin3x05_case.lowBand and the high band), any rows *)
Lemma occ_rear B : rootDate k mod 2=1 ->
 rearG n0 (lin3ya8_z_xt2_prod.ofOld n0 (lin3xs4_roots.occR n0 lin3f27_link.F1)) B=lin3xt2_site.leanRearR k (lin3ya6_one.occBot k B).
Proof.
 intro O. unfold rearG,lin3ya8_z_xt2_prod.ofOld,lin3xs4_roots.occR,lin3xt2_site.leanRearR,lin3ya6_one.occBot. cbn [lin3xt2_prod.gU lin3xt2_prod.gH lin3xt2_prod.gB lin3xs4_product.rU lin3xs4_product.rH lin3xs4_product.rPay lin3xs4_product.rSv].
 rewrite (lin3x05_slot.mark_odd _ O). unfold lin3xs4_product.baseOf. cbn [lin3xs4_product.rPay lin3xs4_product.rSv].
 destruct (lin3e720_land.slots k (S (rootDate k))) as [[[m G] a] b]. reflexivity.
Qed.
Theorem occ_one_B : 7<=k -> rootDate k mod 4=1 -> lin3w43_root.highPrice k (rootDate k) ->
 RootLawB (lin3ya8_z_xt2_prod.ofOld n0 (lin3xs4_roots.occR n0 lin3f27_link.F1)).
Proof.
 intros K M P B c At. rewrite occ_rear by (pose proof (Nat.div_mod_eq (rootDate k) 4);pose proof (Nat.div_mod_eq (rootDate k) 2);pose proof (Nat.mod_upper_bound (rootDate k) 2 ltac:(lia));lia).
 exact (lin3ya6_one.occ_law n B c K M P At).
Qed.
(* THE OCCUPIED ROOT AT C = 3 mod 4: its turn walks once more through row two (lin3ya6_three.again).  The rows part then says where that walk ends. *)
Definition RootLawAgain (R:lin3xt2_prod.rootG) : Prop :=
 forall B B1 c,lin3ya6_three.again k B B1 -> lin3xi2_seed.atRootB n B c -> exists dst,c -[tm]->+ dst /\ siteR n (rearG n0 R B1) dst.
Definition EntryAgain (ws ws1:list lin3f27_fold.rowD) : Prop := forall src:Q*tape,c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 exists c X,src -[tm]->+ c /\ lin3ya3_z_xs4_product.topOK n0 z X /\ lin3xi2_seed.atRootB n (rowsRuns ws X) c /\ lin3ya6_three.again k (rowsRuns ws X) (rowsRuns ws1 X).
Theorem product_again mm R ws ws1 : k=z+7 -> lin3ya3_z_xs4_stop.StopOK n z mm -> WalkG n0 mm R -> RootLawAgain R -> EntryAgain ws ws1 -> lin3ya3_z_xs4_product.RowsOK n0 z (lin3xt2_prod.gF R) ws1 ->
 forall src:Q*tape,c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src -> exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros Kz St W L E Rw. apply (lin3ya8_z_xt2_prod.product_levelG n0 z mm R ws1 Kz St W);[|exact Rw].
 intros src Start Nx. destruct (E src Start Nx) as (c & X & R1 & Top & At & Ag). destruct (L _ _ c Ag At) as (dst & R2 & Site).
 exists dst,X. split;[exact (progress_trans _ _ _ _ R1 R2)|exact (conj Top Site)].
Qed.
Theorem occ_three_B : 7<=k -> rootDate k mod 4=3 -> lin3x05_three.mergePrice k (rootDate k) -> (lin3x05_guard.contact k<=4*4^Z.of_nat (lin3e223_place.upperP k))%Z ->
 RootLawAgain (lin3ya8_z_xt2_prod.ofOld n0 (lin3xs4_roots.occR n0 lin3f27_link.FE)).
Proof.
 intros K M P X B B1 c Ag At.
 assert (O:rootDate k mod 2=1) by (pose proof (Nat.div_mod_eq (rootDate k) 4);pose proof (Nat.div_mod_eq (rootDate k) 2);pose proof (Nat.mod_upper_bound (rootDate k) 2 ltac:(lia));lia).
 replace (rearG n0 (lin3ya8_z_xt2_prod.ofOld n0 (lin3xs4_roots.occR n0 lin3f27_link.FE)) B1) with (lin3xt2_site.leanRearR k (lin3ya6_one.occBot k B1)).
 - exact (lin3ya6_three.three_law n B B1 c K M P X Ag At).
 - unfold rearG,lin3ya8_z_xt2_prod.ofOld,lin3xs4_roots.occR,lin3xt2_site.leanRearR,lin3ya6_one.occBot. cbn [lin3xt2_prod.gU lin3xt2_prod.gH lin3xt2_prod.gB lin3xs4_product.rU lin3xs4_product.rH lin3xs4_product.rPay lin3xs4_product.rSv].
   rewrite (lin3x05_slot.mark_odd _ O). unfold lin3xs4_product.baseOf. cbn [lin3xs4_product.rPay lin3xs4_product.rSv].
   destruct (lin3e720_land.slots k (S (rootDate k))) as [[[m G] a] b]. reflexivity.
Qed.
(* GAP_occ_three up to 23/4 X: the same root, the contact bound of lin3exk_carry.occupied_three23 *)
Theorem occ_three23_B : 7<=k -> rootDate k mod 4=3 -> lin3x05_three.mergePrice k (rootDate k) ->
 (let x:=lin3e573_order.valueAt (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) (rootDate k) (lin3e259_index.markerAt 2 (rootDate k)) in
  1024*4^Z.of_nat (lin3e223_place.upperP k)*x+256*4^Z.of_nat (lin3e223_place.upperP k)+8<=5888*(4^Z.of_nat (lin3e223_place.upperP k)*4^Z.of_nat (lin3e223_place.upperP k)))%Z ->
 RootLawAgain (lin3ya8_z_xt2_prod.ofOld n0 (lin3xs4_roots.occR n0 lin3f27_link.FE)).
Proof.
 intros K M P X B B1 c Ag At.
 assert (O:rootDate k mod 2=1) by (pose proof (Nat.div_mod_eq (rootDate k) 4);pose proof (Nat.div_mod_eq (rootDate k) 2);pose proof (Nat.mod_upper_bound (rootDate k) 2 ltac:(lia));lia).
 replace (rearG n0 (lin3ya8_z_xt2_prod.ofOld n0 (lin3xs4_roots.occR n0 lin3f27_link.FE)) B1) with (lin3xt2_site.leanRearR k (lin3ya6_one.occBot k B1)).
 - exact (lin3ya6_three23.three23_law n B B1 c K M P X Ag At).
 - unfold rearG,lin3ya8_z_xt2_prod.ofOld,lin3xs4_roots.occR,lin3xt2_site.leanRearR,lin3ya6_one.occBot. cbn [lin3xt2_prod.gU lin3xt2_prod.gH lin3xt2_prod.gB lin3xs4_product.rU lin3xs4_product.rH lin3xs4_product.rPay lin3xs4_product.rSv].
   rewrite (lin3x05_slot.mark_odd _ O). unfold lin3xs4_product.baseOf. cbn [lin3xs4_product.rPay lin3xs4_product.rSv].
   destruct (lin3e720_land.slots k (S (rootDate k))) as [[[m G] a] b]. reflexivity.
Qed.
(* a paid row two takes the walk: the old K3 case is an instance *)
Theorem paid_again_old U : 7<=k -> rootDate k mod 4=3 -> lin3e786_switch.secondToll k=true ->
 lin3ya6_three.again k (lin3e786_switch.secondOut k (rootDate k) U) (lin3e786_switch.secondOut k (S (rootDate k)) U).
Proof. exact (lin3ya6_three.paid_again k U). Qed.
End Parts.
