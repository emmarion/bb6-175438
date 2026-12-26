(* lin3xz3_rowcov, by hand (stage lin3xz3): THE ROWS COVER OF PINCH / FOLD, THE GAP AN ARGUMENT, and the cover with the even band.
     rows_of, rows_again_of : if every row j + 5 <= k has a state (lin3xz2_cover.GoodY) or Gap holds, then arrival and rows for every root, or Gap (the text of lin3xz4_cover's section Cover, Gap a variable: a later cover needs only its own row_state).
     row_miss8 = lin3xz4_cover.row_miss6 with only its first case (date + 1 = deadline);  ROWGAPB k = GAP_miss8 k \/ GAP_edge4 k, inside lin3xz4_cover.ROWGAPH (gapB_in);
     row_state8 : a row's state or its gap: the two even cases under 8.67 X are lin3xz3_inst.band_law.   Level a variable, no cap, no width, no test. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xz3_inst lin3xz4_cover lin3xy4_rows lin3xx7_law lin3xy1_near lin3xw9_top lin3xw3_low lin3ya6_gone lin3x05_shape lin3x05_guard lin3e223_place lin3e671_law lin3f27_link lin3xw4b_row lin3e9_unit lin3h78_wide lin3w11_rows lin3xy4_grow lin3ya8_z_xv4_prod lin3e570_row lin3e659_bound.
From Coq Require Import List Arith Lia ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e221_loop lin3e41_tow lin3e20_zone lin3xu0_state lin3xv4_state lin3xv6_kind lin3xv6_link lin3xv6_cover lin3ya6_lean lin3ya6_lcover lin3xy0_cover lin3xx7_cover lin3xy4_state lin3xy4_cover lin3xz2_cover.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation contact := lin3x05_guard.contact.
Local Notation AP := lin3e9_unit.AP.
Local Notation FE := lin3f27_link.FE.
Local Notation RowsL := lin3ya8_z_xv4_prod.RowsL.
Local Notation rowsX := lin3xy4_grow.rowsX.
Local Notation lawRow := lin3xx7_law.lawRow.
Local Opaque lin3e227_upper.tollL AP lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e570_row.rowPrice rootDate lin3e729_caller.returnFields lin3e653_start.horizonX lin3e653_start.horizonY.
Section Cover.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 1<=z.
Hypothesis Rg : k mod 4=2 \/ k mod 4=3.
Variable Gap : Prop.
Hypothesis Row : forall j,j+5<=k -> (exists st,GoodY k j st) \/ Gap.
Theorem states_of len : len+4<=k -> (exists sts,forall i,i<len -> GoodY k i (sts i)) \/ Gap.
Proof.
 induction len as [|len IH];intro Ln;[left;exists (fun _:nat=>Old Lean);intros i I;lia|]. destruct (IH ltac:(lia)) as [(sts & G)|G];[|right;exact G].
 destruct (Row len ltac:(lia)) as [(st & F)|A];[|right;exact A].
 left. exists (fun i=>if i=?len then st else sts i). intros i I. destruct (Nat.eqb_spec i len) as [->|Ne];[exact F|apply G;lia].
Qed.
Theorem clean_of : (exists sts,CleanZ n0 z sts) \/ Gap.
Proof.
 pose proof (m7 n0 z Kz) as K. assert (K9:9<=k) by (pose proof (m2 n0 z Kz Z1 Rg);lia). pose proof (lin3xw9_top.top_dates k K9) as D.
 destruct (states_of (3+z) ltac:(lia)) as [(sts & G0)|G];[|right;exact G].
 assert (T:rU k 0<>rM k 0) by (pose proof (lin3xy1_near.two_far k ltac:(lia));lia).
 assert (G:forall i,i<3+z -> GoodY k i (plainC n0 sts i)) by (intros i I;exact (plainC_good n0 z Kz Z1 Rg sts i ltac:(lia) (G0 i I))).
 assert (N:forall i,xCarry (plainC n0 sts i)=true -> i<3+z -> S i<=z) by (intros i E I;exact (low_carry n0 z Kz Z1 Rg i D (carryY n0 _ i (G i I) E) I)).
 left. exists (plainC n0 sts). split;[exact G|]. split;[exact N|]. split;[|exact (conj T D)].
 intros j J E. pose proof (N j E J) as Lo. split;[exact (wide_up n0 j _ K9 ltac:(lia) (carryY n0 _ j (G j J) E) (G (S j) ltac:(lia)))|].
 intros f U. rewrite (plainC_carry n0) in E. unfold plainC. rewrite E. reflexivity.
Qed.
Theorem rows_of : (exists B,EntryBL n0 z B /\ forall f,RowsL n0 z f B) \/ Gap.
Proof.
 destruct clean_of as [(sts & Cl)|G];[left|right;exact G]. exists (xrowsB k 0 false (rowsX k sts 0 (3+z))). split;[exact (clean_entryX n0 z Kz Z1 Rg sts Cl)|]. intro f. apply (clean_rowsX n0 z Kz Z1 Rg sts Cl false f).
 apply rx_plain;[exact (m7 n0 z Kz)|pose proof (m7 n0 z Kz);lia|exact (proj1 Cl 0 ltac:(lia))].
Qed.
(* the root that walks row two once more: row two's deadline raised by one *)
Theorem rows_again_of : C mod 4=3 -> (contact k<=15*4^Z.of_nat (lin3e223_place.upperP k))%Z ->
 (exists B B1,EntryAgainL n0 z B B1 /\ RowsL n0 z FE B1) \/ Gap.
Proof.
 intros M X. pose proof (m7 n0 z Kz) as K. pose proof (lin3x05_shape.root_big n z Kz) as BC. destruct clean_of as [(sts & Cl)|G];[left|right;exact G].
 pose proof (lin3ya6_gone.raised_two k K M ltac:(lia) X) as Rs.
 exists (xrowsB k 0 false (rowsX k sts 0 (3+z))),(xrowsB k 0 true (rowsX k sts 0 (3+z))).
 split;[exact (with_again n0 z _ _ (clean_entryX n0 z Kz Z1 Rg sts Cl) (againX n0 z Kz Z1 Rg sts Cl M))|exact (clean_rowsX n0 z Kz Z1 Rg sts Cl true FE (raiseX n0 z Kz Z1 Rg sts Cl Rs))].
Qed.
End Cover.
(* WITH THE EVEN BAND *)
Definition row_miss8 k j : Prop := row_missL k j /\ 1<=j /\ S (rU k j)=rM k j.
Definition GAP_miss8 k : Prop := exists j,j+5<=k /\ row_miss8 k j.
Definition ROWGAPB (k:nat) : Prop := GAP_miss8 k \/ GAP_edge4 k.
Theorem gapB_in k : ROWGAPB k -> lin3xz4_cover.ROWGAPH k.
Proof. intros [(j & J & A & B)|G];[left;exists j;exact (conj J (conj A (or_introl B)))|right;exact G]. Qed.
Theorem row_state8 n0 j : let k:=level (S n0) in 8<=k -> j+5<=k -> 24<=rootDate k -> (forall i,j=S i -> 13<=rU k i) ->
 (exists st,GoodY k j st) \/ row_miss8 k j \/ (1<=j /\ row_edge k j).
Proof.
 intros k K8 J Cb H. destruct (lin3xz4_cover.row_stateH n0 j K8 J Cb H) as [G|[(A & B)|G]];[left;exact G| |do 2 right;exact G]. fold k in A,B.
 assert (K:7<=k) by lia. assert (J4:j+4<=k) by lia. pose proof (missL_form k j A) as ((B1 & B2) & _). pose proof A as ((Lt & _) & _).
 destruct (Nat.eq_dec (S (rU k j)) (rM k j)) as [Ed|Ed];[right;left;exact (conj A (conj (near_row k j K8 Ed) Ed))|]. left.
 assert (Tp:(top k j=4^Z.of_nat (dP (rD k j)))%Z) by reflexivity. rewrite Tp in B. pose proof (proj1 (lin3xu0_row.row_reg k j K J4)) as Rs0. pose proof (lin3w11_rows.size_pow _ (proj1 Rs0)) as Sp.
 pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (dP (rD k j))) ltac:(lia) ltac:(lia)) as X0.
 assert (E:rU k j mod 2=0 /\ (100*price k j<867*4^Z.of_nat (dP (rD k j)))%Z).
 { destruct B as [(_ & B)|[(B & C)|(B & C & _)]];[exfalso;exact (Ed B)|split;[exact B|lia]|exact (conj B C)]. }
 destruct E as (Ev & Hi). pose proof (zero_low k j K J4 Cb H) as Z0. pose proof (lin3xy4_law.floor_of k j K J) as F49.
 assert (Fm:rU k j mod 4=3 -> lin3xz3_band.bandFront (dP (rD k j)) (price k j) (rU k j)=lin3f27_link.F1) by (intro M3;exfalso;clear -M3 Ev;pose proof (Nat.div_mod_eq (rU k j) 4);pose proof (Nat.div_mod_eq (rU k j) 2);lia).
 pose proof (lin3xz3_inst.band_law k j K J ltac:(lia) Ev B1 Hi (saved_pos k j (rM k j-1) K J4 ltac:(lia) Z0)) as L. eexists (Any false (fun b T=>lawRow k j (lin3xu0_state.lim k j b) _ T) (fun _=>_)).
 split;[lia|]. split;[exact (lin3xy4_rows.any_law n0 j _ _ K J4 L Fm)|]. split;[exact B2|discriminate].
Qed.
Theorem row_gap8 n0 z j : level (S n0)=z+7 -> 1<=z -> j+5<=level (S n0) -> (exists st,GoodY (level (S n0)) j st) \/ ROWGAPB (level (S n0)).
Proof.
 intros Kz Z1 J. destruct (row_state8 n0 j ltac:(lia) J (c24 n0 z Kz) (fun i Q=>proj1 (Nat.nlt_ge _ _) (lin3xw3_low.no_low13 _ z i Kz ltac:(lia)))) as [G|[A|(A & B)]];[left;exact G|right;left;exists j;exact (conj J A)|do 2 right;exists j;exact (conj A (conj J B))].
Qed.
