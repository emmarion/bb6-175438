(* lin3xv6_entry (stage lin3xv6, ROWS COVER): THE ROWS ALONE AS AN EntryB (lin3ya6_parts): from the level's entry the machine arrives at the root over these rows, whatever the root is.
   entry_pass  : row two by SecondLaw at the root date, rows three and up by lin3xu8's Pass (rows four and up may be Spent, which TailLaw cannot say)
   entry_carry : row two Carry (0 mod 4), row three paid; the text of lin3xu0_arr.entry_zeroP with lin3xu8's two_gen in place of to_two, so rows four and up may be Spent
   entry_again : the same rows with row two paid, walked once more by the occupied root at C = 3 mod 4 (EntryAgain)
   No level cap, no width, no test. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e671_law lin3e668_law lin3e437_six lin3e554_source lin3e729_inner lin3e766_view lin3e786_fields lin3e786_switch lin3e786_test lin3f27_fold lin3f34_rows lin3i22_rear lin3i48_shape lin3i49_final lin3v05_end lin3x05_pass lin3xi2_seed lin3xi2_visit lin3xi2_spent lin3xs4_parts lin3xu0_row lin3xu0_walk lin3xu0_arr lin3xu8_pass lin3ya3_z_xs4_product lin3ya8_z_xu8_entry lin3ya6_parts lin3ya6_three lin3e572_depth lin3e572_real lin3e653_start lin3e565_tail.
From Coq Require Import List Arith Lia ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e41_tow lin3e20_zone lin3e227_upper lin3e570_row lin3xu0_state lin3xu0_arr.
Import ListNotations.
Local Open Scope nat_scope.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation horizonY := lin3e653_start.horizonY.
Local Notation thirdLength := lin3e565_tail.thirdLength.
Local Notation EntryB := lin3ya6_parts.EntryB.
Local Notation Pass := lin3ya8_z_xu8_entry.Pass.
Local Opaque lin3e653_start.horizonX lin3e653_start.horizonY lin3e570_row.rowPrice lin3e729_caller.returnFields lin3e653_find.limitAt lin3e671_law.rootDate.
Section Entry.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation x := (horizonX k).
Local Notation d2 := (lin3e437_six.secondD k).
Local Notation r2 := (lin3e554_source.initialUpper k).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 1<=z.
Lemma k7e : 7<=k. Proof. clear - Kz. lia. Qed.
Theorem entry_pass w2 tl : Pass n0 z tl -> lin3xs4_parts.SecondLaw n0 C w2 -> EntryB n0 z (w2::tl).
Proof.
 intros Pa (S2 & Sl) src Start Nx.
 destruct (lin3ya8_z_xu8_entry.two_gen n0 z Kz Z1 (Z.le_refl _) tl src Pa Nx) as (mid & X & R1 & Top & Bt).
 destruct (lin3e786_fields.to_root n _ mid k7e (proj1 (lin3e786_test.second_decides k k7e) S2) Bt) as (c & R2 & At).
 exists c,X. split;[exact (progress_trans _ _ _ _ R1 R2)|]. split;[exact Top|].
 pose proof (lin3ya6_parts.root_bare n0 _ c At) as A. rewrite Sl in A. exact A.
Qed.
Theorem entry_again w2 w2' tl : C mod 4=3 -> lin3e786_switch.secondToll k=true -> Pass n0 z tl -> lin3xs4_parts.SecondLaw n0 C w2 -> lin3xs4_parts.SecondLaw n0 (S C) w2' ->
 lin3ya6_parts.EntryAgain n0 z (w2::tl) (w2'::tl).
Proof.
 intros M Tl Pa (S2 & Sl) (_ & Sl') src Start Nx.
 destruct (lin3ya8_z_xu8_entry.two_gen n0 z Kz Z1 (Z.le_refl _) tl src Pa Nx) as (mid & X & R1 & Top & Bt).
 destruct (lin3e786_fields.to_root n _ mid k7e (proj1 (lin3e786_test.second_decides k k7e) S2) Bt) as (c & R2 & At).
 exists c,X. split;[exact (progress_trans _ _ _ _ R1 R2)|]. split;[exact Top|].
 pose proof (lin3ya6_parts.root_bare n0 _ c At) as A. rewrite Sl in A. split;[exact A|].
 pose proof (lin3ya6_parts.paid_again_old n0 (rowsRuns tl X) k7e M Tl) as G. rewrite Sl,Sl' in G. exact G.
Qed.
Theorem entry_carry U2 U3 us : length us=S z -> lin3xu8_pass.noCarry us=true -> Facts k 0 ((U2,Carry)::(U3,Paid)::us) ->
 EntryB n0 z (rowsV k 0 false ((U2,Carry)::(U3,Paid)::us)).
Proof.
 intros Ln Q F src Start Nx. pose proof k7e as K. cbn [Facts] in F. destruct F as (F2 & _ & _ & F).
 pose proof (lin3ya8_z_xu8_entry.pass_plain n0 z Kz Z1 us U3 Paid Ln Q ltac:(discriminate) F) as Tl. destruct F as ((Yh & Pd) & _).
 destruct (lin3ya8_z_xu8_entry.two_gen n0 z Kz Z1 (Z.le_refl _) _ src Tl Nx) as (mid & X0 & R1 & Top & Bt).
 cbn [Fact] in F2. cbv zeta in F2. destruct F2 as (O & M4 & C5 & Ch). change (lin3xu0_walk.evenRow d2 r2 x (S (finalK k))) in O. destruct O as (Ev & _ & X12 & _ & Toll & _). change (rU k 0) with x in M4.
 pose proof (proj2 (lin3e786_test.second_train k K) Ch) as Tp.
 change (horizonY k<thirdLength x) in Yh.
 assert (Ce:forall m,lin3i48_shape.cutOK (lin3e572_depth.desc (lin3e572_real.thirdData k 0)) (lin3e572_depth.base (lin3e572_real.thirdData k 0)) (horizonY k) m) by (intro m;right;rewrite (lin3i49_final.third_base k K);exact Pd).
 set (A:=rowsRuns (rowsV k 2 false us) X0).
 assert (Row:forall b,rowsRuns (rowV k 1 b Paid::rowsV k 2 false us) X0=
   lin3e766_view.retryRow (lin3e572_depth.desc (lin3e572_real.thirdData k 0)) (lin3e572_depth.base (lin3e572_real.thirdData k 0)) (horizonY k) (if b then S (thirdLength x) else thirdLength x) A).
 { intro b. rewrite (lin3i48_shape.retry_row _ _ _ _ A (Ce _)),(lin3i49_final.third_base k K). destruct b;reflexivity. }
 change (rowsV k 1 false ((U3,Paid)::us)) with (rowV k 1 false Paid::rowsV k 2 false us) in Bt. rewrite (Row false) in Bt.
 assert (X3:(3<=4^Z.of_nat (dP d2))%Z) by (change 3%Z with (Z.pred (4^1))%Z;assert (4^1<=4^Z.of_nat (dP d2))%Z by (apply Z.pow_le_mono_r;[lia|unfold lin3e437_six.secondD;cbn;unfold Pnx;lia]);lia).
 destruct (lin3xi2_visit.two_arrival n C A mid K (lin3e671_law.root_date k K) (lin3xi2_spent.date40 _ M4 X12) ltac:(change (2*rowPrice d2 r2 x<=11*4^Z.of_nat (dP d2))%Z in C5;clear - C5 X3;lia) Tp Toll Yh Bt) as ((m1 & Run1 & Ar) & Re).
 assert (Ex:lin3xi2_visit.extraTwo k (S (finalK k)) A=rowsRuns (rowsV k 0 false ((U2,Carry)::(U3,Paid)::us)) X0).
 { change (rowsV k 0 false ((U2,Carry)::(U3,Paid)::us)) with ([rowV k 0 false Carry]++(rowV k 1 true Paid::rowsV k 2 false us)).
   rewrite lin3f34_rows.rowsRuns_app,(Row true). unfold lin3xi2_visit.extraTwo. cbv zeta.
   rewrite (lin3f34_rows.extra_row _ _ _ _ _ _ (lin3xi2_spent.mod40 _ M4)). reflexivity. }
 rewrite Ex in Ar,Re.
 exists m1,X0. split;[exact (progress_trans _ _ _ _ R1 Run1)|]. split;[exact Top|exact (conj Ar (conj Re Logic.I))].
Qed.
End Entry.
