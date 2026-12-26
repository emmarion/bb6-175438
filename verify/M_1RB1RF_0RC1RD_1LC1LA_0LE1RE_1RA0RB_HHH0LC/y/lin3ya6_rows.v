(* lin3ya6_rows (stage lin3ya6): THE ROWS OF lin3xu8 AS ROWS PARTS (lin3ya6_parts.EntryB), and the same rows walked once more (EntryAgain).
     rows_pass    : row two by SecondLaw at the root date, the rest any Pass (lin3ya8_z_xu8_entry: unpaid and spent rows from row three up, a bare row three) : EntryB, for every root;
     rows_plain, rows_carry : the two Pass shapes, from the states;
     raised_law   : row two at the later root date S C, paid OR unpaid (odd, spent): SecondLaw n0 (S C);
     again_pass   : those rows with row two walked once more : EntryAgain;
     again_bare   : the bare row two at 0 mod 4, walked once more : EntryAgain.
   So the occupied root at C = 3 mod 4 no longer asks that row two be paid (coupling K3).  Level a variable. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3ya6_parts lin3ya6_bare lin3ya6_again lin3ya6_three lin3ya8_z_xu8_entry lin3ya8_z_xu0_arr lin3xu8_pass lin3xu0_arr lin3xu0_state lin3xu0_walk lin3xu0_arrive lin3xu0_row lin3xe2_row lin3ya0_width lin3xs4_parts lin3ya3_z_xs4_parts lin3ya3_z_xs4_product lin3e786_fields lin3e786_test lin3e786_switch lin3v18_second lin3x05_slot lin3e668_law lin3e671_law lin3e653_start lin3e766_roll lin3f34_rows lin3f27_link lin3f27_fold lin3i22_rear lin3v05_end lin3x05_shape lin3xi2_seed.
From Coq Require Import List Arith Lia ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e41_tow lin3e227_upper lin3e437_six lin3e554_source lin3e570_row lin3e653_start lin3e668_law lin3e671_law lin3f27_link.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt tollL horizonX finalCall lin3e716_iter.rearAfter initialUpper rowPrice rowIn secondD lin3e594_prefix.passGaps rootDate lin3e786_switch.secondToll.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation Wk := lin3v05_end.Wk.
Local Notation rowsV := lin3xu0_state.rowsV.
Local Notation rowV := lin3xu0_state.rowV.
Local Notation Facts := lin3xu0_state.Facts.
Local Notation Fact := lin3xu0_state.Fact.
Local Notation Carry := lin3xu0_state.Carry.
Local Notation Tie := lin3xu0_state.Tie.
Local Notation Paid := lin3xu0_state.Paid.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation SecondLaw := lin3xs4_parts.SecondLaw.
(* a row two of the shape of the even states (one slot, first date S x, x even): one more turn, whatever the slot *)
Theorem row_again k F T : let d:=secondD k in let r:=initialUpper k in let x:=horizonX k in let m:=finalCall (rootDate k) in
 7<=k -> x mod 2=0 -> (rowPrice d r x<tollL (dP d))%Z -> lin3ya6_three.again k (rowRuns d r (S x) (S m) F T) (rowRuns d r (S x) (S (S m)) F T).
Proof.
 intros d r x m K Ev Ch. unfold lin3ya6_three.again,rowRuns. cbv zeta. rewrite (lin3f34_rows.half_even x Ev).
 eexists. eexists. split;[exact (lin3ya6_again.low_again k (rootDate k) _ K (root_date k K) Ch)|reflexivity].
Qed.
Section Rows.
Context {wdt:lin3ya0_width.Width}.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Hypotheses (Kz:k=z+7) (Z1:1<=z).
Lemma r7 : 7<=k. Proof. clear - Kz. lia. Qed.
Lemma r12 : 12<=C. Proof. exact (lin3x05_one.root_large k r7). Qed.
Theorem rows_pass w2 tl : SecondLaw n0 C w2 -> lin3ya8_z_xu8_entry.Pass n0 z tl -> lin3ya6_parts.EntryB n0 z (w2::tl).
Proof.
 intros (S2 & Sl) Ps src Start Nx.
 destruct (lin3ya8_z_xu8_entry.two_gen n0 z Kz Z1 ltac:(lia) tl src Ps Nx) as (mid & X & R1 & Top & Bt).
 destruct (lin3e786_fields.to_root n _ mid r7 (proj1 (lin3e786_test.second_decides k r7) S2) Bt) as (c & R2 & At).
 exists c,X. split;[exact (progress_trans _ _ _ _ R1 R2)|]. split;[exact Top|].
 pose proof (lin3ya6_parts.root_bare n0 _ c At) as A. rewrite Sl in A. exact A.
Qed.
Theorem rows_plain w2 U3 s3 us : length us=S z -> lin3xu8_pass.noCarry us=true -> s3<>Carry -> Facts k 1 ((U3,s3)::us) -> SecondLaw n0 C w2 ->
 lin3ya6_parts.EntryB n0 z (w2::rowsV k 1 false ((U3,s3)::us)).
Proof. intros Ln N N3 F S2. apply (rows_pass w2 _ S2). apply lin3ya8_z_xu8_entry.pass_plain;assumption. Qed.
Theorem rows_carry w2 U3 U4 s4 us : length us=z -> lin3xu8_pass.noCarry us=true -> lin3xu0_arr.okPaid s4=true -> Facts k 1 ((U3,Carry)::(U4,s4)::us) -> SecondLaw n0 C w2 ->
 lin3ya6_parts.EntryB n0 z (w2::rowsV k 1 false ((U3,Carry)::(U4,s4)::us)).
Proof. intros Ln N O4 F S2. apply (rows_pass w2 _ S2). apply lin3ya8_z_xu8_entry.pass_carry;assumption. Qed.
(* row two at the later root date *)
Theorem raised_law s2 : C mod 4=3 -> s2<>Tie -> s2<>Carry -> Fact k 0 s2 -> SecondLaw n0 (S C) (rowV k 0 true s2).
Proof.
 intros M N1 N2 F. pose proof r7 as K. pose proof (lin3x05_slot.final_next C r12 M) as Fn.
 destruct s2;try (exfalso;exact (N1 eq_refl));try (exfalso;exact (N2 eq_refl)).
 1:exact (lin3xu0_arr.head_occ n0 z Kz Z1 Paid r12 M eq_refl F).
 1:exact (lin3xu0_arr.head_occ n0 z Kz Z1 lin3xu0_state.Tall r12 M eq_refl F).
 - destruct (lin3xu0_arr.head_law n0 z Kz Z1 _ N1 N2 F) as (Ok & _). split;[exact Ok|].
   cbn [Fact] in F. cbv zeta in F. destruct F as (_ & O). change (lin3xe2_row.oddRow (secondD k) (initialUpper k) (horizonX k) (S (finalCall C))) in O. destruct O as (Od & J & Cap & Tl & _ & W & _).
   intro U. assert (Hf:S (horizonX k)/2=S (horizonX k/2)) by (pose proof (Nat.div_mod_eq (horizonX k) 2);pose proof (Nat.div_mod_eq (S (horizonX k)) 2);pose proof (Nat.mod_upper_bound (S (horizonX k)) 2 ltac:(lia));lia).
   pose proof (lin3v18_second.second_low_odd k (S C) U (lin3xu0_arr.toll_cheap n0 Tl) Od ltac:(rewrite Fn;lia) Cap (fun _=>or_introl (eq_ind _ (fun a=>_<=a) W _ Hf))) as E.
   rewrite E,Fn. reflexivity.
 - destruct (lin3xu0_arr.head_law n0 z Kz Z1 _ N1 N2 F) as (Ok & _). split;[exact Ok|].
   cbn [Fact] in F. cbv zeta in F. destruct F as (O & _). change (lin3xu0_walk.evenRow (secondD k) (initialUpper k) (horizonX k) (S (finalCall C))) in O. destruct O as (Ev & _ & _ & _ & Tl & _).
   intro U. rewrite (lin3v18_second.second_low_even k (S C) U (lin3xu0_arr.toll_cheap n0 Tl) Ev),Fn. reflexivity.
Qed.
Theorem again_pass w2 w3 tl : C mod 4=3 -> SecondLaw n0 C w2 -> SecondLaw n0 (S C) w3 -> lin3ya8_z_xu8_entry.Pass n0 z tl -> lin3ya6_parts.EntryAgain n0 z (w2::tl) (w3::tl).
Proof.
 intros M S2 (_ & S3) Ps src Start Nx. destruct (rows_pass w2 tl S2 Ps src Start Nx) as (c & X & R1 & Top & At).
 exists c,X. split;[exact R1|]. split;[exact Top|]. split;[exact At|].
 pose proof (lin3ya6_again.any_again k (rowsRuns tl X) r7 M r12) as A. rewrite (proj2 S2),S3 in A. exact A.
Qed.
Theorem again_bare U2 U3 us : length us=S z -> List.forallb (fun p=>lin3xu0_arrive.quiet (snd p)) us=true -> Facts k 0 ((U2,Carry)::(U3,Paid)::us) ->
 lin3ya6_parts.EntryAgain n0 z (rowsV k 0 false ((U2,Carry)::(U3,Paid)::us)) (rowsV k 0 true ((U2,Carry)::(U3,Paid)::us)).
Proof.
 intros Ln Q F src Start Nx. destruct (lin3ya6_bare.bare_entry n0 z Kz Z1 U2 U3 us Ln Q F src Start Nx) as (c & X & R1 & Top & At).
 exists c,X. split;[exact R1|]. split;[exact Top|]. split;[exact At|].
 cbn [Facts] in F. destruct F as (F2 & _). cbn [Fact] in F2. cbv zeta in F2. destruct F2 as (O & _). change (lin3xu0_walk.evenRow (secondD k) (initialUpper k) (horizonX k) (S (finalCall C))) in O. destruct O as (Ev & _ & _ & _ & Tl & _).
 exact (row_again k (lin3xu0_walk.bareSlot k 0) (rowsRuns (rowsV k 1 true ((U3,Paid)::us)) X) r7 Ev Tl).
Qed.
End Rows.
