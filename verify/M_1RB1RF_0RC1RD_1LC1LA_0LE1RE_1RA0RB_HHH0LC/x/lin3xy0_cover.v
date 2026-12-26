(* lin3xy0_cover (stage lin3xy0; text of lin3ya6_lcover's cover by work/lin3xy0/gen_cover.py, with ~gone_tall dropped): THE ROWS COVER WITHOUT THE GAPS OF AN EXTRA VISIT.
     ROWGAPT : lin3ya6_lcover.ROWGAPL without GAP_carry_tallL;  gapT_in : ROWGAPT is inside ROWGAPL, so it is false where that is (lin3ya6_false.row_false);
     rows_coverT, rows_cover_againT : arrival and rows for every root, and for the occupied root at C = 3 mod 4 (row two read one call later), or ROWGAPT.
       GAP_again_tall, GAP_again_lean and GAP_carry_tallL are no disjuncts any more: lin3xy0_row.rw_tall, rw_lean_any.
   Level a variable, no cap, no width, no test. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xy0_row lin3ya6_lean lin3ya6_gone lin3ya6_rows lin3ya6_parts lin3xv4_link lin3xv4_prod lin3xv4_pass lin3xv4_entry lin3ya8_z_xv4_link lin3ya8_z_xv4_state lin3ya8_z_xv4_prod lin3ya8_z_xt0_tall lin3ya8_z_xu0_level lin3xu0_level lin3xu0_row lin3xu0_arr lin3xu8_pass lin3xs6_z_f10_guard lin3f27_link lin3f27_fold lin3i49_form lin3i48_shape lin3e671_law lin3e668_law lin3e223_place lin3x05_guard lin3x05_shape lin3e573_order lin3e659_bound lin3e570_row lin3e227_upper lin3e9_unit lin3e714_train lin3w48_c_w12_level lin3xe2_num lin3w12_guards lin3h78_wide lin3e584_row lin3xs4_parts lin3e42_fast lin3e38_sz lin3w11_rows lin3f34_rows lin3ya6_three.
From Coq Require Import List Arith Lia ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e221_loop lin3e41_tow lin3e20_zone lin3xu0_state lin3xv4_state lin3xv6_kind lin3xv6_link lin3xv6_cover lin3ya6_lean lin3ya6_lcover.
Import ListNotations.
Local Open Scope nat_scope.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation contact := lin3x05_guard.contact.
Local Notation AP := lin3e9_unit.AP.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation F1 := lin3f27_link.F1.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation liftP := lin3f27_fold.liftP.
Local Notation limit := lin3e714_train.limit.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation walkB := lin3ya8_z_xv4_link.walkB.
Local Notation RowsL := lin3ya8_z_xv4_prod.RowsL.
Local Notation again := lin3ya6_three.again.
Local Notation rOK := lin3xs6_z_f10_guard.rOK.
Local Opaque lin3e227_upper.tollL AP valueAt wideMarker lin3e570_row.rowPrice rootDate lin3e729_caller.returnFields lin3e653_start.horizonX lin3e653_start.horizonY.
Definition ROWGAPT (k:nat) : Prop := GAP_missL k \/ GAP_edge k \/ GAP_spent_high k \/ GAP_carry_high k \/ GAP_two_tie k \/ GAP_carry_upL k \/ GAP_carry_nextL k \/ ROWGAP_date k.
Theorem gapT_in k : ROWGAPT k -> ROWGAPL k.
Proof. unfold ROWGAPT,ROWGAPL. tauto. Qed.
Theorem gapL_split k : ROWGAPL k -> ROWGAPT k \/ GAP_carry_tallL k.
Proof. unfold ROWGAPT,ROWGAPL. tauto. Qed.
Theorem rowsE_walkT k : 7<=k -> forall len j b f,j+len+3<=k -> (forall i,j<=i<j+len -> GoodE k i) ->
 (forall i,j<=i -> S i<j+len -> kindE k i=Reg Carry -> kindE k (S i)=Reg Paid) -> (0<len -> RW k j b f) ->
 forall lo hi,Z.to_nat (10+Z.of_nat (j+len)-536870912)+(liftP len (dP (rD k j))+39)<=lo -> hi+erowsG k j b (rowsE k j len)+4<=limit (dP (rD k j)) ->
 walkB (10+Z.of_nat j)%Z (dP (rD k j)) (f,3) (elast f (rowsE k j len),3) lo hi (erowsG k j b (rowsE k j len)) len (erowsB k j b (rowsE k j len)).
Proof.
 intro K. induction len as [|len IH];intros j b f Ln G Ca Rw lo hi Lo Hi;[exact (lin3ya8_z_xv4_state.walk_none _ _ _ _ _)|].
 rewrite rowsE_S in Hi|-*. cbn [erowsG erowsB elast] in Hi|-*. set (st:=kindE k j) in *. set (f1:=enextS f (Z.of_nat (rU k j)) st) in *.
 pose proof (Rw ltac:(lia)) as R0. unfold RW in R0. fold st f1 in R0.
 destruct len as [|len].
 - cbn [rowsE List.seq List.map erowsG erowsB elast lin3f27_fold.liftP] in *. rewrite Nat.add_0_r in *. apply R0;[lia|exact Hi].
 - assert (R1:RW k (S j) (eCarry st) f1).
   { destruct (eCarry st) eqn:Ec;[|exact (rw_plain k (S j) f1 K ltac:(lia) (G (S j) ltac:(lia)))].
     assert (E:kindE k j=Reg Carry) by (unfold st in Ec;destruct (kindE k j) as [s|];[destruct s;try discriminate Ec;reflexivity|discriminate Ec]).
     pose proof (Ca j (le_n _) ltac:(lia) E) as P1. pose proof (proj1 (proj2 (proj2 (G j ltac:(lia))))) as Fj. rewrite E in Fj. cbn [eFact] in Fj.
     apply (lin3xy0_row.rw_tall k (S j) K ltac:(lia) f1 (G (S j) ltac:(lia)) P1 (carry_raises k j K ltac:(lia) Fj)). unfold f1,st. rewrite E. discriminate. }
   pose proof (IH (S j) (eCarry st) f1 ltac:(lia) (fun i I=>G i ltac:(lia)) (fun i I1 I2=>Ca i ltac:(lia) ltac:(lia)) (fun _=>R1)) as W1.
   rewrite (lin3xu0_row.row_next_size k j K ltac:(lia)) in W1.
   pose proof (lin3i49_form.limit_mono (dP (rD k j)) (Pnx (dP (rD k j))) ltac:(unfold Pnx;lia)) as LM. pose proof (lin3i49_form.lift_le (S len) (Pnx (dP (rD k j)))) as LL.
   change (liftP (S (S len)) (dP (rD k j))) with (liftP (S len) (Pnx (dP (rD k j)))) in Lo.
   change (S (S len)) with (1+S len). refine (lin3ya8_z_xv4_state.walk_app _ _ _ (f1,3) _ lo (lo+2*S len) hi _ _ 1 _ _ _ eq_refl _ _).
   + apply R0;[lia|lia].
   + replace (10+Z.of_nat j+Z.of_nat 1)%Z with (10+Z.of_nat (S j))%Z by lia. change (liftP 1 (dP (rD k j))) with (Pnx (dP (rD k j))). apply W1;[replace (S j+S len) with (j+S (S len)) by lia;exact Lo|lia].
Qed.
Section Cover.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 1<=z.
Hypothesis Rg : k mod 4=2 \/ k mod 4=3.
Local Notation rows := (rowsE k 0 (3+z)).
Local Notation ups := (rowsE k 2 (S z)).
Definition CleanT : Prop := (forall i,i<3+z -> GoodE k i) /\ (forall i,2<=i<3+z -> kindE k i<>Reg Carry) /\ (forall j,j<=1 -> kindE k j=Reg Carry -> kindE k (S j)=Reg Paid) /\
 rU k 0<>rM k 0 /\ topDates k.
Theorem clean_orT : CleanT \/ ROWGAPT k.
Proof.
 pose proof (m7 n0 z Kz) as K. destruct (all_goodE n0 z Kz Z1 Rg (3+z) ltac:(lia)) as [G|G];[|right;unfold ROWGAPT;tauto]. destruct (none_upE n0 z Kz Z1 Rg (S z) ltac:(lia)) as [N|N];[|right;unfold ROWGAPT;tauto].
 destruct (Nat.eq_dec (rU k 0) (rM k 0)) as [T|T];[right;unfold ROWGAPT,GAP_two_tie;tauto|].
 destruct (top_dec n0 z Kz Z1 Rg) as [D|D];[|right;unfold ROWGAPT,ROWGAP_date;tauto].
 assert (One:forall j,j<=1 -> (kindE k j=Reg Carry -> kindE k (S j)=Reg Paid) \/ ROWGAPT k).
 { intros j J. destruct (carryE_dec n0 j) as [E|E];[|left;intro H;contradiction]. pose proof (proj1 (carryE_iff n0 _) E) as Cj.
   destruct (kind_dec (kindOf k (S j)) Paid) as [P|P].
   - left. intros _. exact (paid_reg k (S j) K ltac:(lia) (proj1 (kind_paid _ _) P)).
   - right. unfold ROWGAPT. do 6 right. left. exists j. split;[exact J|]. split;[exact Cj|]. intro Q. exact (P (proj2 (kind_paid _ _) Q)). }
 destruct (One 0 ltac:(lia)) as [A0|A0];[|right;exact A0]. destruct (One 1 ltac:(lia)) as [A1|A1];[|right;exact A1].
 left. split;[exact G|]. split;[intros i I;apply N;lia|]. split;[intros [|[|j]] J;[exact A0|exact A1|lia]|]. exact (conj T D).
Qed.
(* the arrival over rows three and up *)
Theorem pass_upsT : CleanT -> lin3xv4_entry.PassL n0 z (erowsB k 1 false (rowsE k 1 (2+z))).
Proof.
 intros (G & N & A & _). pose proof (m7 n0 z Kz) as K. assert (Fs:eFacts k 1 (rowsE k 1 (2+z))) by (apply factsE_K;intros i I;apply G;lia).
 destruct (carryE_dec n0 1) as [E|E].
 - pose proof (A 1 (le_n _) E) as P. pose proof (upB_is n0 z) as U. intros R c Start. rewrite <-(U R (fun _=>P)). unfold upB. rewrite E.
   change (2+z) with (S (S z)) in Fs. rewrite !rowsE_S,E,P in Fs. cbn [eFacts eFact] in Fs. destruct Fs as (F3 & _ & _ & F4 & _ & _ & F5).
   exact (pass_carryL n0 z Kz Z1 _ (rowsE_len k 3 z) (noneE k z 3 (fun i I=>N i ltac:(lia))) F3 F4 F5 R c Start).
 - change (2+z) with (S (S z)) in Fs|-*. rewrite rowsE_S in Fs|-*. exact (lin3xv4_entry.pass_mixed n0 z Kz Z1 _ _ _ (rowsE_len k 2 (S z)) (noneE k (S z) 2 (fun i I=>N i ltac:(lia))) E Fs).
Qed.
Theorem clean_entryT : CleanT -> EntryBL n0 z (erowsB k 0 false rows).
Proof.
 intro Cl. pose proof (pass_upsT Cl) as Ps. pose proof Cl as (G & N & A & T & _). pose proof (m7 n0 z Kz) as K. pose proof (proj1 (proj2 (proj2 (G 0 ltac:(lia))))) as F0.
 destruct (carryE_dec n0 0) as [E|E].
 - pose proof (A 0 ltac:(lia) E) as P. apply (ext_B n0 z _ _ (fun X=>eq_sym (rows_bare n0 z false X E P))). rewrite E in F0. pose proof (proj1 (proj2 (proj2 (G 1 ltac:(lia))))) as F1'. rewrite P in F1'. cbn [eFact] in F0,F1'.
   apply (entry_carryL n0 z Kz Z1 (erowsB k 2 false ups) F0 F1'). change (2+z) with (S (S z)) in Ps. rewrite rowsE_S,P in Ps. exact Ps.
 - apply (ext_B n0 z _ _ (fun X=>eq_sym (rows_head n0 z false X E))). destruct (leans_dec k 0) as [L|L].
   + rewrite (kindE_lean k 0 L) in F0|-*. exact (entry_lean n0 z Kz Z1 _ F0 Ps).
   + rewrite (kindE_reg k 0 L) in F0,E|-*. cbn [eFact erowB] in F0|-*.
     apply (entry_plainL n0 z Kz Z1 _ _ (lin3xu0_arr.head_law n0 z Kz Z1 (kindOf k 0) (fun H=>T (proj1 (tie_kind _ _) H)) (fun H=>E (f_equal Reg H)) F0) Ps).
Qed.
(* THE LAST FRONT *)
Lemma last_f1T f : CleanT -> elast f rows=F1.
Proof.
 intros (G & N & A & T & (D0 & D1 & D2 & D3 & D4)). pose proof (m7 n0 z Kz) as K. replace (3+z) with (z+3) by lia. rewrite rowsE_app,elast_app. generalize (elast f (rowsE k 0 z)). intro g. rewrite Nat.add_0_l.
 change 3 with (S (S (S 0))). rewrite !rowsE_S. cbn [elast rowsE List.seq List.map].
 replace (k-7) with z in * by lia. replace (k-6) with (S z) in * by lia. replace (k-5) with (S (S z)) in * by lia.
 destruct (G z ltac:(lia)) as (Ua & _). destruct (G (S z) ltac:(lia)) as (Ub & _ & Fb & _). destruct (G (S (S z)) ltac:(lia)) as (Uc & _).
 assert (S0:lin3w48_c_w12_level.slotOf (Z.of_nat (rU k z))=1) by (unfold lin3w48_c_w12_level.slotOf;pose proof (Nat.div_mod_eq (rU k z) 4);pose proof (Z.div_mod (Z.of_nat (rU k z)-9) 4 ltac:(lia));pose proof (Z.mod_pos_bound (Z.of_nat (rU k z)-9) 4 ltac:(lia));lia).
 assert (S1:lin3w48_c_w12_level.slotOf (Z.of_nat (rU k (S z)))=2) by (unfold lin3w48_c_w12_level.slotOf;pose proof (Nat.div_mod_eq (rU k (S z)) 4);pose proof (Z.div_mod (Z.of_nat (rU k (S z))-9) 4 ltac:(lia));pose proof (Z.mod_pos_bound (Z.of_nat (rU k (S z))-9) 4 ltac:(lia));lia).
 assert (S2:lin3w48_c_w12_level.slotOf (Z.of_nat (rU k (S (S z))))=0) by (unfold lin3w48_c_w12_level.slotOf;pose proof (Nat.div_mod_eq (rU k (S (S z))) 4);pose proof (Z.div_mod (Z.of_nat (rU k (S (S z)))-9) 4 ltac:(lia));pose proof (Z.mod_pos_bound (Z.of_nat (rU k (S (S z)))-9) 4 ltac:(lia));lia).
 assert (M3:(Z.of_nat (rU k (S z)) mod 4=3)%Z) by (change 4%Z with (Z.of_nat 4);rewrite <-Nat2Z.inj_mod,D1;reflexivity).
 assert (Fa:enextS g (Z.of_nat (rU k z)) (kindE k z)<>F1).
 { destruct D3 as [E3|E3];[rewrite (tie_reg k z E3)|rewrite (paid_reg k z K ltac:(lia) E3)];cbn [enextS nextS];rewrite S0;[destruct g|];discriminate. }
 assert (Fb1:forall h,h<>F1 -> enextS h (Z.of_nat (rU k (S z))) (kindE k (S z))=F1).
 { intros h H. destruct (kindE k (S z)) as [s|];[|cbn [enextS];unfold leanNext;rewrite M3;reflexivity]. pose proof (Nat.div_mod_eq (rU k (S z)) 4) as Dv. destruct s;cbn [enextS nextS];rewrite ?S1;try reflexivity.
   - destruct h;try reflexivity. exfalso. exact (H eq_refl).
   - unfold lin3xe2_num.oddFront. rewrite M3. reflexivity.
   - cbn [eFact] in Fb. destruct Fb as (_ & M4 & _). lia. }
 rewrite (Fb1 _ Fa),(tie_reg k (S (S z)) D4). cbn [enextS nextS]. rewrite S2. reflexivity.
Qed.
Lemma elowT : CleanT -> lin3xv4_prod.elow rows=true.
Proof. intros (_ & N & _). unfold lin3xv4_prod.elow. change (3+z) with (S (S (S z))). rewrite !rowsE_S. cbn [List.skipn]. exact (noneE k (S z) 2 (fun i I=>N i ltac:(lia))). Qed.
(* THE ROWS, row two's walk given *)
Theorem clean_rowsT b f : CleanT -> RW k 0 b f -> RowsL n0 z f (erowsB k 0 b rows).
Proof.
 intros Cl Rw. pose proof Cl as (G & N & A & _). pose proof (m7 n0 z Kz) as K.
 assert (Fs:eFacts k 0 rows) by (apply factsE_K;intros i I;apply G;lia).
 pose proof (rowsE_walkT k K (3+z) 0 b f ltac:(lia) (fun i I=>G i ltac:(lia)) ltac:(intros i _ I E;destruct (Nat.le_gt_cases i 1) as [L|L];[exact (A i L E)|exfalso;exact (N i ltac:(lia) E)]) (fun _=>Rw)) as W.
 rewrite (last_f1T f Cl) in W. exists (erowsG k 0 b rows),3. split.
 - rewrite (lin3xu0_level.old_rows k z K). pose proof (lin3xv4_prod.egrow n0 rows K 0 b Fs) as Gr. rewrite rowsE_len in Gr. pose proof (lin3xv4_prod.ecosts_low n0 b rows (elowT Cl)) as Co. pose proof (lin3ya8_z_xu0_level.sum_small n0 z Kz (m2 n0 z Kz Z1 Rg)) as Sm. lia.
 - intros lo hi Lo Hi. change (10+Z.of_nat 0)%Z with 10%Z in W. change (dP (rD k 0)) with (Pnx (lin3e223_place.upperP k)) in W.
   apply W;[rewrite (lin3i48_shape.scale_top k z);replace (10+Z.of_nat (0+(3+z)))%Z with (13+Z.of_nat z)%Z by lia;exact Lo|lia].
Qed.
Theorem rows_coverT : (exists B,EntryBL n0 z B /\ forall f,RowsL n0 z f B) \/ ROWGAPT k.
Proof.
 destruct clean_orT as [Cl|G];[left|right;exact G]. exists (erowsB k 0 false rows). split;[exact (clean_entryT Cl)|]. intro f. apply (clean_rowsT false f Cl).
 apply rw_plain;[exact (m7 n0 z Kz)|pose proof (m7 n0 z Kz);lia|exact (proj1 Cl 0 ltac:(lia))].
Qed.
(* THE OCCUPIED ROOT AT C = 3 mod 4: row two's deadline raised by one *)
Theorem rows_cover_againT : C mod 4=3 -> (contact k<=15*4^Z.of_nat (lin3e223_place.upperP k))%Z ->
 (exists B B1,EntryAgainL n0 z B B1 /\ RowsL n0 z FE B1) \/ ROWGAPT k.
Proof.
 intros M X. pose proof (m7 n0 z Kz) as K. pose proof (lin3x05_shape.root_big n z Kz) as BC. destruct clean_orT as [Cl|G];[|right;exact G].
 pose proof Cl as (G & N & A & T & _). pose proof (G 0 ltac:(lia)) as G0. pose proof (proj1 (proj2 (proj2 G0))) as F0.
 pose proof (lin3ya6_gone.raised_two k K M ltac:(lia) X) as Rs. assert (T1:kindOf k 0<>Tie) by (intro H;exact (T (proj1 (tie_kind _ _) H))).
 assert (Ag:forall X,again k (erowsB k 0 false rows X) (erowsB k 0 true rows X)).
 { intro Y. destruct (carryE_dec n0 0) as [E|E].
   - pose proof (A 0 ltac:(lia) E) as P. rewrite !(rows_bare n0 z _ Y E P). rewrite E in F0. exact (carry_again n0 z Kz _ M F0).
   - rewrite !(rows_head n0 z _ Y E). destruct (leans_dec k 0) as [L|L].
     + rewrite (kindE_lean k 0 L) in F0|-*. exact (lean_again n0 z Kz Z1 _ F0).
     + rewrite (kindE_reg k 0 L) in F0,E|-*. cbn [eFact erowB] in F0|-*. pose proof (fun H=>E (f_equal Reg H)) as Nc.
       exact (plain_again n0 z Kz _ _ _ M ltac:(lia) (lin3xu0_arr.head_law n0 z Kz Z1 (kindOf k 0) T1 Nc F0) (lin3ya6_rows.raised_law n0 z Kz Z1 (kindOf k 0) M T1 Nc F0)). }
 assert (Done:RW k 0 true FE -> exists B B1,EntryAgainL n0 z B B1 /\ RowsL n0 z FE B1).
 { intro R. exists (erowsB k 0 false rows),(erowsB k 0 true rows). split;[exact (with_again n0 z _ _ (clean_entryT Cl) Ag)|exact (clean_rowsT true FE Cl R)]. }
 destruct (leans_dec k 0) as [L|L].
 - left. apply Done. apply (lin3xy0_row.rw_lean_any k 0 K ltac:(lia) FE G0 L Rs). discriminate.
 - pose proof (kindE_reg k 0 L) as E. destruct (kind_dec (kindOf k 0) Paid) as [P|P].
   + left. apply Done. apply (lin3xy0_row.rw_tall k 0 K ltac:(lia) FE G0);[rewrite E,P;reflexivity|exact Rs|discriminate].
   + left. apply Done. rewrite E in F0. cbn [eFact] in F0.
     assert (Ls:lin3ya6_gone.lowS (kindOf k 0)=true) by (unfold kindOf in P,T1|-*;destruct (rU k 0=?rM k 0);[exfalso;exact (T1 eq_refl)|];destruct (rowToll k 0<=?price k 0)%Z;[exfalso;exact (P eq_refl)|];destruct (Nat.odd (rU k 0));[reflexivity|];destruct (rU k 0 mod 4=?2);reflexivity).
     exact (rw_link k 0 true FE _ E (lin3ya6_gone.raise_low k 0 K ltac:(lia) (kindOf k 0) _ FE Ls F0 eq_refl Rs ltac:(discriminate))).
Qed.
End Cover.
