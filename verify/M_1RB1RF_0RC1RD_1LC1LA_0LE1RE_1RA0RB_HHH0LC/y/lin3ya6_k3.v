(* lin3ya6_k3 (stage lin3ya6): THE OCCUPIED ROOT AT C = 3 mod 4, contact at most 11/2 X, OVER ANY ROW TWO, PAID OR NOT, at one or two visits.
     three_price : the merge price holds for every contact with 15 A <= 352 X (A = 4 contact + 12 P + 16): no toll asked;
     three_step  : the level step from the stop, the rows part EntryAgain and the raised rows' walk;
     three_rows  : row two by SecondLaw at C and at S C, the rest any Pass;   three_bare : row two bare at 0 mod 4;
     three_ok    : in the old form too, a root part ROOT_OK at every stop (its rows then have row two at the date S C);
     root_cover3 : the cover of lin3xv5_cover with K3 and K6 gone: every root has a part ROOT_OK or is in one of five gaps in (contact, date residue) alone;
     k3_step     : the window COUPLED_K3 of lin3xv2_cover (row two unpaid, A <= 16 X) steps.
   GAP_occ_three (16 X < A) is closed up to contact 11/2 X.  Above that the root law still holds up to 23/4 X (lin3ya6_parts.occ_three23_B), but the slot after the
   root's turn has no bound proved there (lin3x93_wide.wide_bandW stops at 11/2 X).  Level a variable. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3x05_one lin3e9_unit lin3ya6_parts lin3ya6_two lin3ya6_rows lin3ya6_again lin3ya8_z_xv2_cover lin3xv5_cover lin3e786_switch lin3ya8_z_xu8_entry lin3ya8_z_xt2_prod lin3ya3_z_xs4_product lin3ya3_z_xs4_stop lin3xs4_parts lin3xs4_roots lin3xv2_cover lin3xt7_root lin3x05_case lin3x05_three lin3x05_merge lin3exk_carry lin3w43_root lin3w48_c_w43_level lin3w22_mid lin3xe3_root lin3e773_lower lin3e772_index lin3e669_origin lin3i08_join lin3f27_link lin3xu0_state lin3xu0_arrive lin3ya0_width lin3i22_rear lin3v05_end lin3e83_law lin3e671_law.
From Coq Require Import List Arith Lia ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e41_tow lin3e221_loop lin3e223_place lin3e257_measured lin3e671_law.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e227_upper.tollL rootDate lin3e699_guard.lastTurn upperP.
Local Notation contact := lin3x05_guard.contact.
Local Notation FE := lin3f27_link.FE.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation Wk := lin3v05_end.Wk.
Local Notation Carry := lin3xu0_state.Carry.
Local Notation Paid := lin3xu0_state.Paid.
Lemma contact_pos k : 7<=k -> rootDate k mod 2=1 -> (0<=contact k)%Z.
Proof. intros K O. exact (proj2 (lin3x05_three.root_digit k _ K (root_date k K) O)). Qed.
Theorem three_price k : 7<=k -> rootDate k mod 4=3 -> (15*(12*Z.of_nat (upperP k)+16+4*contact k)<=352*4^Z.of_nat (upperP k))%Z -> lin3x05_three.mergePrice k (rootDate k).
Proof.
 intros K M Hi. pose proof (lin3ya6_two.odd_of _ 3 (or_intror eq_refl) M) as O. pose proof (root_date k K) as F.
 pose proof (lin3i08_join.root_scale k) as Sc.
 destruct (Z_le_gt_dec (12*Z.of_nat (upperP k)+16+4*contact k) (16*4^Z.of_nat (upperP k))) as [A16|A16].
 - destruct (lin3xt7_root.occ_tri k O ltac:(unfold lin3e772_index.chargeAt;cbv zeta;rewrite Sc;exact A16)) as [L|[Mi|H]].
   + exact (lin3x05_three.inside_price k _ K F (lin3x05_case.low_price k L)).
   + exact (lin3x05_merge.middle_root k K O Mi).
   + apply (lin3exk_carry.high_merges k _ K F). split;[exact O|]. split;[exact (contact_pos k K O)|]. right.
     change (lin3e573_order.valueAt (lowD k 3) (lin3e504_hist.due k 0) (rootDate k) (lin3e259_index.markerAt 2 (rootDate k))) with (contact k).
     unfold lin3w48_c_w43_level.highBand,lin3e772_index.chargeAt in H |- *. cbv zeta in H |- *. rewrite Sc in *. clear - H. split;lia.
 - apply (lin3exk_carry.high_merges k _ K F). split;[exact O|]. split;[exact (contact_pos k K O)|]. right.
   change (lin3e573_order.valueAt (lowD k 3) (lin3e504_hist.due k 0) (rootDate k) (lin3e259_index.markerAt 2 (rootDate k))) with (contact k).
   unfold lin3e772_index.chargeAt. cbv zeta. rewrite Sc.
   pose proof (lin3xe3_root.big_up k K) as B. pose proof (lin3w22_mid.upper_big k K) as U. split;lia.
Qed.
Lemma wide_charge k : 7<=k -> (2*contact k<=11*4^Z.of_nat (upperP k))%Z -> (15*(12*Z.of_nat (upperP k)+16+4*contact k)<=352*4^Z.of_nat (upperP k))%Z.
Proof. intros K H. pose proof (lin3xe3_root.big_up k K) as B. pose proof (lin3w22_mid.upper_big k K) as U. lia. Qed.
Section Three.
Context {wdt:lin3ya0_width.Width}.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation X := (4^Z.of_nat (upperP k))%Z.
Hypotheses (Kz:k=z+7) (P64:(64<=lin3e83_law.pK k)%Z).
Local Notation occE := (lin3ya8_z_xt2_prod.ofOld n0 (lin3xs4_roots.occR n0 FE)).
Definition steps : Prop := forall src:Q*tape,c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src -> exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Lemma h7 : 7<=k. Proof. clear - Kz. lia. Qed.
Theorem three_law : C mod 4=3 -> (2*contact k<=11*X)%Z -> lin3ya6_parts.RootLawAgain n0 occE.
Proof.
 intros M H. pose proof h7 as K. apply (lin3ya6_parts.occ_three23_B n0 K M (three_price k K M (wide_charge k K H))).
 cbv zeta. change (lin3e573_order.valueAt (lowD k 3) (lin3e504_hist.due k 0) C (lin3e259_index.markerAt 2 C)) with (contact k).
 pose proof (lin3w22_mid.upper_big k K) as U. pose proof (contact_pos k K (lin3ya6_two.odd_of _ 3 (or_intror eq_refl) M)) as Q0. set (Y:=X) in *.
 assert (Y1:(1024<=Y)%Z) by (clear - U;lia). clear - Y1 H Q0. clearbody Y. nia.
Qed.
Theorem three_step mm ws ws1 : lin3ya3_z_xs4_stop.StopOK n z mm -> C mod 4=3 -> (2*contact k<=11*X)%Z ->
 lin3ya6_parts.EntryAgain n0 z ws ws1 -> lin3ya3_z_xs4_product.RowsOK n0 z FE ws1 -> steps.
Proof.
 intros St M H E Rw. pose proof h7 as K. refine (lin3ya6_parts.product_again n0 z mm occE ws ws1 Kz St _ (three_law M H) E Rw).
 apply (lin3ya6_two.occ_walk n0 z Kz P64 FE mm);[exact (proj2 (proj2 (three_price k K M (wide_charge k K H))))|right;exact (conj M H)|right;exact (conj M eq_refl)|exact St].
Qed.
Theorem three_rows mm w2 w3 tl : 1<=z -> lin3ya3_z_xs4_stop.StopOK n z mm -> C mod 4=3 -> (2*contact k<=11*X)%Z ->
 lin3xs4_parts.SecondLaw n0 C w2 -> lin3xs4_parts.SecondLaw n0 (S C) w3 -> lin3ya8_z_xu8_entry.Pass n0 z tl -> lin3ya3_z_xs4_product.RowsOK n0 z FE (w3::tl) -> steps.
Proof. intros Z1 St M H S2 S3 Ps Rw. exact (three_step mm _ _ St M H (lin3ya6_rows.again_pass n0 z Kz Z1 w2 w3 tl M S2 S3 Ps) Rw). Qed.
Theorem three_bare mm U2 U3 us : 1<=z -> lin3ya3_z_xs4_stop.StopOK n z mm -> C mod 4=3 -> (2*contact k<=11*X)%Z ->
 length us=S z -> List.forallb (fun p=>lin3xu0_arrive.quiet (snd p)) us=true -> lin3xu0_state.Facts k 0 ((U2,Carry)::(U3,Paid)::us) ->
 lin3ya3_z_xs4_product.RowsOK n0 z FE (lin3xu0_state.rowsV k 0 true ((U2,Carry)::(U3,Paid)::us)) -> steps.
Proof. intros Z1 St M H Ln Q F Rw. exact (three_step mm _ _ St M H (lin3ya6_rows.again_bare n0 z Kz Z1 U2 U3 us Ln Q F) Rw). Qed.
Theorem k3_step mm ws ws1 : lin3xv2_cover.COUPLED_K3 k -> lin3ya3_z_xs4_stop.StopOK n z mm -> lin3ya6_parts.EntryAgain n0 z ws ws1 -> lin3ya3_z_xs4_product.RowsOK n0 z FE ws1 -> steps.
Proof. intros (M & (_ & A16) & _) St E Rw. exact (three_step mm ws ws1 St M ltac:(lia) E Rw). Qed.
Theorem three_ok mm : C mod 4=3 -> (2*contact k<=11*X)%Z -> lin3ya8_z_xv2_cover.ROOT_OK n0 z mm.
Proof.
 intros M H. pose proof h7 as K. exists (S C),occE. split.
 - exact (lin3ya6_two.occ_walk n0 z Kz P64 FE mm (proj2 (proj2 (three_price k K M (wide_charge k K H)))) (or_intror (conj M H)) (or_intror (conj M eq_refl))).
 - intros U c At. exact (three_law M H _ _ c (lin3ya6_again.any_again k U K M (lin3x05_one.root_large k K)) (lin3ya6_parts.root_bare n0 U c At)).
Qed.
(* what is left of GAP_occ_three *)
Definition GAP_occ_three2 : Prop := C mod 4=3 /\ (11*X<2*contact k /\ contact k<=lin3e9_unit.AP (upperP k))%Z.
Theorem root_cover3 mm : lin3xs4_parts.Vis n0 mm ->
 lin3ya8_z_xv2_cover.ROOT_OK n0 z mm \/ lin3xv2_cover.GAP_mid_one k \/ lin3xv5_cover.GAP_occ_one2 k \/ GAP_occ_three2 \/ lin3xv2_cover.GAP_miss_odd k \/ lin3xv2_cover.GAP_miss_even k.
Proof.
 intro V. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (upperP k)) ltac:(lia) ltac:(lia)) as X0.
 destruct (lin3ya8_z_xv2_cover.root_cover n0 z Kz P64 mm V) as [H|[H|[H|[H|[H|[H|[H|H]]]]]]].
 - left. exact H.
 - right. left. exact H.
 - destruct H as (M & Lo & XA). destruct (Z_le_gt_dec (15*(12*Z.of_nat (upperP k)+16+4*contact k)) (352*X)) as [B|B].
   + left. exact (lin3ya6_two.high_ok n0 z Kz P64 mm M ltac:(lia) B).
   + do 2 right. left. split;[exact M|split;[lia|exact XA]].
 - destruct H as (M & Lo & XA). destruct (Z_le_gt_dec (2*contact k) (11*X)) as [B|B].
   + left. exact (three_ok mm M B).
   + do 3 right. left. split;[exact M|split;[lia|exact XA]].
 - do 4 right. left. exact H.
 - do 5 right. exact H.
 - destruct H as (M & (_ & A16) & _). left. exact (three_ok mm M ltac:(lia)).
 - destruct H as (M & ((Lo & Hi) & _) & _). left. exact (lin3ya6_two.high_ok n0 z Kz P64 mm M Lo ltac:(lia)).
Qed.
End Three.
