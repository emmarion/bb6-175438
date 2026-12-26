(* lin3ya6_level (stage lin3ya6): A PINCH OR FOLD LEVEL FROM ITS STOP, or a named gap.
     again_carry : EntryAgain for row two bare at 0 mod 4 over a paid row three and any rows without a carry (lin3ya6_rows.again_bare asked quiet rows);
     rows_low_again : off ROWGAP, row two UNPAID (odd, spent or carry): the rows of the occupied root at C = 3 mod 4.  This closes COUPLED_K3 of lin3xv6_cover, marker 0 saved or gone (lin3ya6_gone.raised_two, raise_low);
     level_or_gap : stop -> the level step, or ROOTGAP (four gaps, lin3ya6_class), or ROWGAP (lin3xv6_cover), or row two PAID and TALL with marker 0 gone under the root C = 3 mod 4 (GAP_again_tall).
   Level a variable, no cap.  Not a statement that the machine never halts. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3ya6_class lin3ya6_proot lin3ya6_prows lin3ya6_gone lin3ya6_parts lin3ya6_rows lin3ya6_prod lin3xv6_entry lin3xv6_use lin3ya3_z_xs4_product lin3ya8_z_xt0_tall lin3xu0_row lin3xu0_arr lin3xu8_pass lin3xu0_walk lin3xu0_level lin3f27_link lin3f27_fold lin3e671_law lin3e668_law lin3e223_place lin3x05_guard lin3x05_shape lin3e83_law lin3e437_six lin3e554_source lin3e653_start lin3w48_c_w12_level lin3xe2_num.
From Coq Require Import List Arith Lia ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e221_loop lin3xu0_state lin3ya1_cond lin3ya1_parts lin3xv6_kind lin3xv6_link lin3xv6_cover.
Import ListNotations.
Local Open Scope nat_scope.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation contact := lin3x05_guard.contact.
Local Notation upperP := lin3e223_place.upperP.
Local Notation F1 := lin3f27_link.F1.
Local Notation FE := lin3f27_link.FE.
Local Notation RowsOK := lin3ya3_z_xs4_product.RowsOK.
Local Notation EntryAgain := lin3ya6_parts.EntryAgain.
Local Opaque lin3e227_upper.tollL lin3e9_unit.AP lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e570_row.rowPrice lin3e671_law.rootDate lin3e729_caller.returnFields lin3e653_start.horizonX lin3e653_start.horizonY.
Section Level.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Hypotheses (Kz:k=z+7) (Z1:1<=z) (Rg:k mod 4=2 \/ k mod 4=3).
Lemma v7 : 7<=k. Proof. clear - Kz. lia. Qed.
Theorem again_carry U2 U3 us : length us=S z -> lin3xu8_pass.noCarry us=true -> Facts k 0 ((U2,Carry)::(U3,Paid)::us) ->
 EntryAgain n0 z (rowsV k 0 false ((U2,Carry)::(U3,Paid)::us)) (rowsV k 0 true ((U2,Carry)::(U3,Paid)::us)).
Proof.
 intros Ln Q F src Start Nx. destruct (lin3xv6_entry.entry_carry n0 z Kz Z1 U2 U3 us Ln Q F src Start Nx) as (c & X & R1 & Top & At).
 exists c,X. split;[exact R1|]. split;[exact Top|]. split;[exact At|].
 cbn [Facts] in F. destruct F as (F2 & _). cbn [Fact] in F2. cbv zeta in F2. destruct F2 as (O & _). change (lin3xu0_walk.evenRow (lin3e437_six.secondD k) (lin3e554_source.initialUpper k) (lin3e653_start.horizonX k) (S (lin3e668_law.finalCall C))) in O. destruct O as (Ev & _ & _ & _ & Tl & _).
 exact (lin3ya6_rows.row_again k (lin3xu0_walk.bareSlot k 0) (lin3f27_fold.rowsRuns (rowsV k 1 true ((U3,Paid)::us)) X) v7 Ev Tl).
Qed.
Local Notation rows := (rowsK k 0 (3+z)).
(* the last front is F1: the three top rows of a clean level.  The same end as in lin3xv6_cover.clean_rows, there inside its proof *)
Lemma last_f1 f : Clean n0 z -> List.last (rowsFr f rows) f=F1.
Proof.
 intros (G & N & A & T & (D0 & D1 & D2 & D3 & D4)). pose proof v7 as K.
   destruct (last_three k z 0 f f) as (g & E). replace (3+z) with (z+3) by lia. rewrite E. rewrite !Nat.add_0_l.
   replace (k-7) with z in * by lia. replace (k-6) with (S z) in * by lia. replace (k-5) with (S (S z)) in * by lia.
   rewrite (proj2 (tie_kind k (S (S z))) D4). destruct (G z ltac:(lia)) as (Ua & _). destruct (G (S z) ltac:(lia)) as (Ub & Fb & _). destruct (G (S (S z)) ltac:(lia)) as (Uc & _).
   assert (S0:lin3w48_c_w12_level.slotOf (Z.of_nat (rU k z))=1) by (unfold lin3w48_c_w12_level.slotOf;pose proof (Nat.div_mod_eq (rU k z) 4);pose proof (Z.div_mod (Z.of_nat (rU k z)-9) 4 ltac:(lia));pose proof (Z.mod_pos_bound (Z.of_nat (rU k z)-9) 4 ltac:(lia));lia).
   assert (S1:lin3w48_c_w12_level.slotOf (Z.of_nat (rU k (S z)))=2) by (unfold lin3w48_c_w12_level.slotOf;pose proof (Nat.div_mod_eq (rU k (S z)) 4);pose proof (Z.div_mod (Z.of_nat (rU k (S z))-9) 4 ltac:(lia));pose proof (Z.mod_pos_bound (Z.of_nat (rU k (S z))-9) 4 ltac:(lia));lia).
   assert (S2:lin3w48_c_w12_level.slotOf (Z.of_nat (rU k (S (S z))))=0) by (unfold lin3w48_c_w12_level.slotOf;pose proof (Nat.div_mod_eq (rU k (S (S z))) 4);pose proof (Z.div_mod (Z.of_nat (rU k (S (S z)))-9) 4 ltac:(lia));pose proof (Z.mod_pos_bound (Z.of_nat (rU k (S (S z)))-9) 4 ltac:(lia));lia).
   assert (Fa:nextS g (Z.of_nat (rU k z)) (kindOf k z)<>F1).
   { destruct D3 as [E3|E3];[rewrite (proj2 (tie_kind k z) E3)|rewrite (proj2 (kind_paid k z) E3)];cbn [nextS];rewrite S0;[destruct g|];discriminate. }
   assert (Fb1:forall h,h<>F1 -> nextS h (Z.of_nat (rU k (S z))) (kindOf k (S z))=F1).
   { intros h H. pose proof (Nat.div_mod_eq (rU k (S z)) 4) as Dv. destruct (kindOf k (S z));cbn [nextS];rewrite ?S1;try reflexivity.
     - destruct h;try reflexivity. exfalso. exact (H eq_refl).
     - unfold lin3xe2_num.oddFront. assert (M3:(Z.of_nat (rU k (S z)) mod 4=3)%Z) by (change 4%Z with (Z.of_nat 4);rewrite <-Nat2Z.inj_mod,D1;reflexivity). rewrite M3. reflexivity.
     - destruct Fb as (_ & M4 & _). lia. }
   rewrite (Fb1 _ Fa). cbn [nextS]. rewrite S2. reflexivity.
Qed.
Theorem rows_low_again : C mod 4=3 -> (contact k<=15*4^Z.of_nat (upperP k))%Z -> Clean n0 z -> kindOf k 0<>Paid ->
 exists ws ws1,EntryAgain n0 z ws ws1 /\ RowsOK n0 z FE ws1.
Proof.
 intros M X15 Cl NP. pose proof v7 as K. pose proof (lin3x05_shape.root_big n z Kz) as BC. pose proof Cl as (G & N & A & T & (D0 & D1 & D2 & D3 & D4)).
 assert (Fs:Facts k 0 rows) by (apply facts_K;intros i I;apply G;lia).
 pose proof (lin3ya6_gone.raised_two k K M ltac:(lia) X15) as Rs.
 assert (F0:Fact k 0 (kindOf k 0)) by exact (proj1 (proj2 (G 0 ltac:(lia)))).
 assert (Ls:lin3ya6_gone.lowS (kindOf k 0)=true) by (unfold kindOf in NP,T|-*;destruct (rU k 0=?rM k 0);[exfalso;exact (T eq_refl)|];destruct (rowToll k 0<=?price k 0)%Z;[exfalso;exact (NP eq_refl)|];destruct (Nat.odd (rU k 0));[reflexivity|];destruct (rU k 0 mod 4=?2);reflexivity).
 exists (rowsV k 0 false rows),(rowsV k 0 true rows). split.
 - destruct (kind_dec (kindOf k 0) Carry) as [E|E].
   + destruct (A 0 ltac:(lia) E) as (P & _). rewrite rows_two in Fs|-*. rewrite E,P in Fs|-*. apply again_carry;[apply rowsK_len|apply (none_list n0 z Kz Z1 Rg);intros i I;apply N;lia|exact Fs].
   + assert (Q:forall b,rowsV k 0 b rows=rowV k 0 b (kindOf k 0)::rowsV k 1 false (rowsK k 1 (2+z))) by (intro b;change rows with ((Z.of_nat (rU k 0),kindOf k 0)::rowsK k 1 (2+z));cbn [rowsV];destruct (kindOf k 0);try reflexivity;exfalso;exact (E eq_refl)). rewrite !Q.
     exact (lin3ya6_rows.again_pass n0 z Kz Z1 _ _ _ M (lin3xu0_arr.head_law n0 z Kz Z1 (kindOf k 0) T E F0) (lin3ya6_rows.raised_law n0 z Kz Z1 (kindOf k 0) M T E F0) (clean_pass n0 z Kz Z1 Rg Cl E)).
 - (* the links: row two from the raised row's own link, the rest as before *)
   pose proof (links_of k K (3+z) 0 false FE ltac:(lia) (fun i I=>G i ltac:(lia)) ltac:(intros i _ I E;destruct (Nat.le_gt_cases i 1) as [L|L];[exact (A i L E)|exfalso;exact (N i ltac:(lia) E)]) ltac:(discriminate)) as Lk.
   refine (lin3ya6_prows.links_rows n0 z Kz true rows FE ltac:(pose proof (z2 n0 z Kz Z1 Rg);lia) (rowsK_len k 0 (3+z)) ltac:(exact (none_list n0 z Kz Z1 Rg 2 (S z) ltac:(intros i I;apply N;lia))) (last_f1 FE Cl) Fs _).
   pose proof (lin3ya6_gone.raise_low k 0 K ltac:(lia) (kindOf k 0) _ FE Ls F0 eq_refl Rs ltac:(discriminate)) as L1. change (10+Z.of_nat 0)%Z with 10%Z in L1,Lk.
   change rows with ((Z.of_nat (rU k 0),kindOf k 0)::rowsK k 1 (2+z)) in Lk|-*.
   cbn [rowsV rowsFr List.map] in Lk|-*. cbv zeta in Lk|-*. pose proof (rowV_size k 0 true (kindOf k 0)) as Sz. cbn [lin3ya8_z_xt0_tall.linksAt] in Lk|-*.
   destruct (rowV k 0 false (kindOf k 0)) as [[[[d0 r0] u0] m0] v0]. destruct (rowV k 0 true (kindOf k 0)) as [[[[d1 r1] u1] m1] v1]. destruct Lk as (_ & _ & Lr). exact (conj Sz (conj L1 Lr)).
Qed.
Theorem level_or_gap : (64<=lin3e83_law.pK k)%Z -> stopC n0 z ->
 regStep n0 z \/ lin3ya6_class.ROOTGAP n0 \/ ROWGAP k \/ (C mod 4=3 /\ (4*contact k<=23*4^Z.of_nat (upperP k))%Z /\ GAP_again_tall k).
Proof.
 intros P64 St. destruct (clean_or n0 z Kz Z1 Rg) as [Cl|G];[|do 2 right;left;exact G].
 destruct (lin3ya6_class.root_classes n0 z Kz P64) as [D|[(M & H & Ag)|G]];[| |right;left;exact G].
 - left. apply (lin3ya6_prod.class_step n0 z Kz St). left. split;[exact D|]. exists (rowsV k 0 false rows). split;[exact (clean_entry n0 z Kz Z1 Rg Cl)|]. intro f. apply (clean_rows n0 z Kz Z1 Rg false f Cl). discriminate.
 - pose proof (Z.pow_nonneg 4 (Z.of_nat (upperP k)) ltac:(lia)) as X0. destruct (kind_dec (kindOf k 0) Paid) as [P|P].
   + destruct (rows_cover_again n0 z Kz Z1 Rg M ltac:(lia)) as [E|[G|[G|G]]].
     * left. apply (lin3ya6_prod.class_step n0 z Kz St). right. exact (conj Ag E).
     * do 2 right. left. exact G.
     * exfalso. exact (G (proj1 (kind_paid k 0) P)).
     * do 3 right. exact (conj M (conj H G)).
   + left. apply (lin3ya6_prod.class_step n0 z Kz St). right. split;[exact Ag|]. exact (rows_low_again M ltac:(lia) Cl P).
Qed.
End Level.
