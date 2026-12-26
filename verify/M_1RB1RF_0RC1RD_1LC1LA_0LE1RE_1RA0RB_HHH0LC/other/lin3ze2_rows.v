(* lin3ze2_rows, by hand (stage lin3ze2): THE ROW ONE SHORT OF ITS DEADLINE, UNPAID (lin3xy7_cover.row_short) READ BY THE CHILD: lin3ya4_short0.ShortRead k j, one theorem per case of lin3xz1_rows.
   short_odd   : an odd date, price at most AP;   short_spent : a date 2 mod 4, 15 A <= 352 X;   short_carry : a date 0 mod 4, 15 A <= 352 X (the layer; asks nothing of the row above);   short_cell : a date 0 mod 4, 399.9 X < 15 A <= 472 X;
   short_split : ShortRead from these four and the four others (missed odd, far, band, strip) given as premises.
   Level a variable; no cap, no width, no test. *)
From L3 Require lin3ze2_child1 lin3ze2_plain lin3ze2_cellrow lin3ya4_short0 lin3xz1_state lin3xz1_rows lin3xz1_plain lin3xz1_spent lin3xz1_walk lin3xz6_cell lin3xz9_gate lin3xz9_law lin3ya1_final lin3xe2_row lin3xu0_row lin3xu2_core lin3e9_unit lin3e772_index lin3e729_slots lin3e725_tag lin3xs6_z_f10_guard lin3f27_link.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone lin3e41_tow lin3e227_upper lin3xu0_state lin3xv6_kind lin3xv6_link.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Local Opaque tollL lin3e570_row.rowPrice lin3e729_caller.returnFields lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e671_law.rootDate lin3e766_roll.afterPasses.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation AP := lin3e9_unit.AP.
Local Notation AnyF := lin3xz1_state.AnyF.
Local Notation ShortRead := lin3ya4_short0.ShortRead.
Local Notation chargeAt := lin3e772_index.chargeAt.
Lemma any_ext k j c Bd nx nx' : (forall b f,nx b f=nx' b f) -> AnyF k j c Bd nx -> AnyF k j c Bd nx'.
Proof.
 intros E (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8). split;[exact A1|]. split;[exact A2|]. split;[exact A3|]. split;[exact A4|].
 split;[intros b fr lo hi H1 H2 H3;rewrite <-E;exact (A5 b fr lo hi H1 H2 H3)|]. split;[intro C;destruct (A6 C) as (B1 & B2);split;[exact B1|intros b f;rewrite <-E;exact (B2 b f)]|].
 split;[exact A7|]. intros M b f N. rewrite <-E. exact (A8 M b f N).
Qed.
Section Row.
Variables k j : nat.
Hypothesis K : 7<=k.
Hypothesis J5 : j+5<=k.
Hypothesis J1 : 1<=j.
Hypothesis Jm : S (rU k j)=rM k j.
Local Notation d := (rD k j).
Local Notation r := (rR k j).
Local Notation u := (rU k j).
Local Notation P := (dP (rD k j)).
Local Notation y := (price k j).
Local Notation X := (4^Z.of_nat (dP (rD k j)))%Z.
Theorem short_odd : (y<=AP P)%Z -> u mod 2=1 -> ShortRead k j.
Proof.
 intros Cap Od. pose proof (lin3xz1_rows.plain1 k j K J5 J1 Jm Cap) as H. assert (Tl:(y<tollL P)%Z) by (eapply lin3xz1_rows.toll1;eassumption).
 exists false,(lin3xz1_plain.oddSlot d r u),(lin3xe2_row.lowFront u),(lin3xz1_plain.oddF1 u). split;[|split;[discriminate|split;[exact (lin3xz1_plain.tags_half d r u (S j) H)|]]].
 - apply (lin3xz1_rows.edge_state k j K J5 J1 Jm (lin3xz1_plain.oddSlot d r u) (lin3xe2_row.lowFront u) (lin3xz1_plain.oddF1 u) Tl).
   + intros A R z c Fl Wk St Rt. exact (lin3xz1_plain.odd_visit d r u (S j) H Od A R z c ltac:(rewrite Jm;exact (lin3xu0_row.date_stop k j K)) Fl Wk St Rt).
   + intros mg R0 R1. exact (lin3xz1_plain.odd_E d r u (S j) H Od mg R0 R1).
   + intros mg R0 R1. exact (lin3xz1_plain.odd_F1 d r u (S j) H Od mg R0 R1).
   + exact (lin3xz1_plain.tags_half d r u (S j) H).
   + intro M. unfold lin3xe2_row.lowFront. rewrite M. reflexivity.
 - intros mg R0 R1. destruct (lin3ze2_plain.odd_reads d r u (S j) H mg Od R0 R1) as (A & B). split;[exact (lin3ze2_child1.zero_read _ _ _ _ A)|exact (lin3ze2_child1.one_read _ _ _ _ B)].
Qed.
Theorem short_spent : (y<=AP P)%Z -> u mod 4=2 -> (15*chargeAt P y<=352*X)%Z -> ShortRead k j.
Proof.
 intros Cap M Ch. pose proof (lin3xz1_rows.plain1 k j K J5 J1 Jm Cap) as H. assert (Tl:(y<tollL P)%Z) by (eapply lin3xz1_rows.toll1;eassumption).
 exists false,(lin3e729_slots.slotRuns P (lin3xz1_spent.fields d r u)),F1,FV. split;[|split;[discriminate|split;[exact (lin3xz1_plain.tags_half d r u (S j) H)|]]].
 - apply (lin3xz1_rows.edge_state k j K J5 J1 Jm (lin3e729_slots.slotRuns P (lin3xz1_spent.fields d r u)) F1 FV Tl).
   + intros A R z c Fl Wk St Rt. exact (lin3xz1_spent.spent_visit1 d r u (S j) H M A R z c ltac:(eapply lin3xz1_rows.over1;eassumption) ltac:(eapply lin3xz1_rows.row_train;eassumption) ltac:(eapply lin3xz1_rows.room1;eassumption) Fl Wk St Rt).
   + intros mg R0 R1. exact (lin3xz1_spent.spent_E d r u (S j) H M mg R0 R1).
   + intros mg R0 R1. exact (lin3xz1_spent.spent_F1 d r u (S j) H M mg R0 R1).
   + exact (lin3xz1_plain.tags_half d r u (S j) H).
   + reflexivity.
 - intros mg R0 R1. destruct (lin3ze2_plain.spent_reads d r u (S j) H mg M R0 R1) as (A & B). split;[exact (lin3ze2_child1.zero_read _ _ _ _ A)|exact (lin3ze2_child1.one_read _ _ _ _ B)].
Qed.
End Row.
(* date 0 mod 4 : the level as level (S n0) *)
Theorem short_carry k j : 9<=k -> j+5<=k -> 1<=j -> S (rU k j)=rM k j -> (price k j<=AP (dP (rD k j)))%Z -> rU k j mod 4=0 -> (15*chargeAt (dP (rD k j)) (price k j)<=352*4^Z.of_nat (dP (rD k j)))%Z -> ShortRead k j.
Proof.
 intros K9 J5 J1 Jm Cap M Ch. assert (K:7<=k) by lia. pose proof (lin3xz1_rows.date49 k j K J5) as U49. pose proof (lin3xz1_rows.plain1 k j K J5 J1 Jm Cap) as H.
 assert (W:lin3xz9_gate.edgeWide k j) by (split;[exact M|split;[exact Jm|split;[lia|exact Ch]]]).
 exists true,(fun T=>trailRuns [lin3xz9_law.slotGap k j] T),FE,F1. split;[|split;[intros _;exact M|split;[exact (lin3xz1_plain.tags_half _ _ _ (S j) H)|]]].
 - pose proof (lin3ya1_final.level_five k K9) as E. pose proof (fun a b c=>lin3xz9_law.carry_one (k-5) j a b c) as C. cbv zeta in C. rewrite E in C. exact (C K J5 W).
 - intros mg R0 R1. destruct (lin3ze2_plain.carry_reads _ _ _ (S j) H mg M Ch R0 R1) as (A & B). split;[exact (lin3ze2_child1.zero_read _ _ _ _ A)|exact (lin3ze2_child1.one_read _ _ _ _ B)].
Qed.
Theorem short_cell k j : 9<=k -> j+5<=k -> 1<=j -> S (rU k j)=rM k j -> (price k j<=AP (dP (rD k j)))%Z -> rU k j mod 4=0 -> (3999*4^Z.of_nat (dP (rD k j))<150*chargeAt (dP (rD k j)) (price k j))%Z -> (15*chargeAt (dP (rD k j)) (price k j)<=472*4^Z.of_nat (dP (rD k j)))%Z -> ShortRead k j.
Proof.
 intros K9 J5 J1 Jm Cap M Lo Hi. assert (K:7<=k) by lia. pose proof (lin3xz1_rows.plain1 k j K J5 J1 Jm Cap) as H.
 assert (W:lin3xz9_law.cellRow k j) by exact (conj M (conj Jm (conj Lo Hi))).
 exists false,(lin3xz9_law.cellSlot k j),FV,FV. split;[|split;[discriminate|split;[exact (lin3xz1_plain.tags_half _ _ _ (S j) H)|]]].
 - apply (any_ext k j false _ (fun _ _=>FV));[intros b f;destruct b,f;reflexivity|].
   pose proof (lin3ya1_final.level_five k K9) as E. pose proof (fun a b c=>lin3xz9_law.cell_one1 (k-5) j a b c) as C. cbv zeta in C. rewrite E in C. exact (C K J5 W).
 - intros mg R0 R1. pose proof (lin3xz6_cell.cell_one _ _ _ _ (lin3xz9_law.cell_edge k j K J5 W)) as C1. pose proof (lin3xz9_law.cell_free k j K J5 W) as Ap. unfold chargeAt in Lo,Hi.
   split;[apply lin3ze2_child1.zero_read;exact (lin3ze2_cellrow.cell_read _ _ _ _ C1 Lo Hi Ap mg R0 R1)|apply lin3ze2_child1.one_read;exact (lin3ze2_cellrow.cell_F1 _ _ _ _ C1 Lo Hi Ap mg R0 R1)].
Qed.
