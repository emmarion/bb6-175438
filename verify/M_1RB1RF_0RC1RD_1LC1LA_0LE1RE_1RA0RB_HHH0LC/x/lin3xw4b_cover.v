From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3r_rules lin3e666_tail lin3e674_clock lin3e729_caller lin3w11_rows lin3d25_window lin3s6_kd lin3e9_inv lin3e35_hcr lin3e714_train lin3e584_row lin3e270_range lin3xw4_res lin3xw4_num lin3xw4_visit lin3xw4_read lin3xw4_link lin3xw4_row lin3xw4b_link lin3xw4b_read lin3xw4b_row lin3xw4b_gap lin3xv9_deep lin3xv4_link lin3ya8_z_xv4_link lin3xv6_kind lin3xv6_cover lin3xu0_row lin3xu2_core lin3xu2_row lin3xu2_seed lin3e775_seed lin3e772_index lin3e774_residue lin3h78_wide lin3e305_room lin3i12_fee lin3e659_bound lin3e570_row lin3e716_iter lin3e729_row lin3e729_caller lin3e227_upper lin3e9_unit lin3e38_sz lin3e35_kap lin3e108_end lin3e672_budget lin3xe3_num lin3e42_fast lin3e664_prefix lin3e636_ports lin3e20_zone lin3f27_link lin3xs6_z_f10_guard lin3b2_rle lin3xe5_cut.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e41_tow lin3e774_residue lin3xu2_core lin3xu2_seed.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation price := lin3xv6_kind.price.
Local Notation row_miss := lin3xv6_kind.row_miss.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation AP := lin3e9_unit.AP.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation RegSz := lin3e38_sz.RegSz.
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Notation Pnx := lin3e20_zone.Pnx.
Local Opaque AP tollL lin3e570_row.rowPrice wideMarker lin3xu0_row.rU lin3xu0_row.rM lin3xu0_row.rD lin3xu0_row.rR lin3e671_law.rootDate.
Local Open Scope Z_scope.
(* lin3xw4b_cover (stage lin3xw4b): WHAT IS LEFT OF GAP_miss after the lean (lin3xv4), the strips (lin3xw4) and the whole train (here).
   miss_rest2 / GAP_rest2 : the rests of lin3xw4_row, the whole-train band 128/15 .. 8.67 X replaced by its two thin sets
   gap_shrinks2 : GAP_miss k -> GAP_rest2 k, or a row that is a leanDate, a deepDate or a trainDate
   rest2_971    : ~ GAP_rest2 971 (the gap is not true at every level) *)
Section Row.
Variables (k j:nat).
Local Notation d := (rD k j).
Local Notation r := (rR k j).
Local Notation P := (dP (rD k j)).
Local Notation y := (price k j).
Local Notation X := (4^Z.of_nat (dP (rD k j))).
Definition miss_rest2 : Prop :=
 ((rU k j mod 2=0)%nat /\ y<8*X+11*Z.of_nat P+95) \/
 ((rU k j mod 2=0)%nat /\ 100*y<867*X /\ (lin3xw4b_row.thinBelow k j \/ lin3xw4b_row.thinAbove k j)) \/
 1066*X<100*y \/
 S (rU k j)=rM k j \/ (rU k j<2*(16*k+80))%nat \/ wideMarker d r (rM k j-1)=0%nat.
Lemma rest2_rest : miss_rest2 -> lin3xw4_row.miss_rest k j.
Proof.
 intro M. unfold lin3xw4_row.miss_rest. unfold miss_rest2,lin3xw4b_row.thinBelow,lin3xw4b_row.thinAbove in M.
 destruct M as [M|[(E & L & [(U & _)|(A & _)])|M]];[tauto| | |tauto].
 - right. left. tauto.
 - right. left. split;[exact E|]. split;[|exact L]. unfold lin3xw4_row.underLimit. pose proof (scale_pos (P-P/2)). lia.
Qed.
End Row.
Definition GAP_rest2 (k:nat) : Prop := exists j,(j+5<=k)%nat /\ row_miss k j /\ miss_rest2 k j.
Theorem rest2_971 : ~GAP_rest2 971.
Proof. intros (j & J & M & R). exact (lin3xw4b_gap.rest_971 (ex_intro _ j (conj J (conj M (rest2_rest 971 j R))))). Qed.
Theorem gap_shrinks2 k : (7<=k)%nat -> lin3xv6_cover.GAP_miss k -> GAP_rest2 k \/
 exists j,(j+5<=k)%nat /\ row_miss k j /\ (lin3xv4_link.leanDate (rD k j) (rR k j) (rU k j) (rM k j) (S j) \/ (exists n,lin3xw4_link.deepDate (rD k j) (rR k j) (rU k j) (rM k j) (S j) n) \/
  lin3xw4b_link.trainDate (rD k j) (rR k j) (rU k j) (rM k j) (S j)).
Proof.
 intros K (j & J & M). destruct (lin3xw4_row.miss_split k j K ltac:(lia) M) as [A|[A|A]].
 - right. exists j. split;[exact J|]. split;[exact M|]. left. exact A.
 - right. exists j. split;[exact J|]. split;[exact M|]. right. left. exact A.
 - unfold lin3xw4_row.miss_rest in A.
   destruct (Nat.eq_dec (S (rU k j)) (rM k j)) as [E4|E4];[left;exists j;split;[exact J|split;[exact M|unfold miss_rest2;tauto]]|].
   destruct (Nat.lt_ge_cases (rU k j) (2*(16*k+80))) as [E5|E5];[left;exists j;split;[exact J|split;[exact M|unfold miss_rest2;tauto]]|].
   destruct (Nat.eq_dec (wideMarker (rD k j) (rR k j) (rM k j-1)) 0) as [E6|E6];[left;exists j;split;[exact J|split;[exact M|unfold miss_rest2;tauto]]|].
   destruct A as [A|[(Ev & U & L)|[A|A]]].
   + left. exists j. split;[exact J|]. split;[exact M|]. unfold miss_rest2. tauto.
   + destruct (lin3xw4b_row.rest_split k j K ltac:(lia) U L) as [T|Th].
     * right. exists j. split;[exact J|]. split;[exact M|]. right. right.
       refine (lin3xw4b_row.train_date k j K ltac:(lia) (rM k j) _ Ev T). destruct M as (Jm & _). unfold lin3xw4_row.rowDate. lia.
     * left. exists j. split;[exact J|]. split;[exact M|]. right. left. exact (conj Ev (conj L Th)).
   + left. exists j. split;[exact J|]. split;[exact M|]. unfold miss_rest2. tauto.
   + exfalso. destruct A as [A|[A|A]];[exact (E4 A)|lia|exact (E6 A)].
Qed.
