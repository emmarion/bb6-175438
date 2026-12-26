(* lin3xw4_row (stage lin3xw4): THE DEEP DATE AT ROW j OF LEVEL k, any j, and what is left of the gap `row_miss` (lin3xv6_kind) after class A.
   strip_find  : every price past the slot marker with 15 A <= 512 X - 40 * 4^(P - P/2) lies on a strip S n with S n <= P/2 : the ladder of forms has no other hole than its limit 512
   deep_date   : such a row at an even date is a deepDate, for some n
   deep_row    : visit and reading of that row, in any clock; the tape is the one of strip S n
   miss_rest / miss_split : a row in the gap is leaned (lin3xv4), deep (here), or in one of the named rests; miss_rest is what GAP_miss of lin3xv6_cover shrinks to.
   No level cap, no width, no test. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3r_rules lin3e666_tail lin3e674_clock lin3e729_caller lin3w11_rows lin3d25_window lin3s6_kd lin3e9_inv lin3e35_hcr lin3e714_train lin3e584_row lin3e270_range lin3xw4_res lin3xw4_num lin3xw4_visit lin3xw4_read lin3xw4_link lin3xv4_link lin3ya8_z_xv4_link lin3xv6_kind lin3xv6_cover lin3xu0_row lin3xu2_core lin3xu2_row lin3xu2_seed lin3e775_seed lin3e772_index lin3e774_residue lin3h78_wide lin3e305_room lin3i12_fee lin3e659_bound lin3e570_row lin3e716_iter lin3e729_row lin3e729_caller lin3e227_upper lin3e9_unit lin3e38_sz lin3e35_kap lin3e108_end lin3e672_budget lin3xe3_num lin3e42_fast lin3e664_prefix lin3e636_ports lin3e20_zone lin3f27_link lin3xs6_z_f10_guard lin3b2_rle lin3xe5_cut.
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
Lemma strip_up P x N : 15*(lin3e775_seed.lowStart P x+raise P 1)<8*scale P -> 8*scale P<=15*(lin3e775_seed.lowStart P x+raise P (S (S N))) ->
 exists n,(n<=N)%nat /\ onStrip P (S n) x.
Proof.
 intros Lo. induction N as [|N IH];intro Hi.
 - exists O. split;[lia|]. exact (conj Lo Hi).
 - destruct (Z_le_gt_dec (8*scale P) (15*(lin3e775_seed.lowStart P x+raise P (S (S N))))) as [A|A].
   + destruct (IH A) as (n & L & O). exists n. split;[lia|exact O].
   + exists (S N). split;[lia|]. split;[lia|exact Hi].
Qed.
(* the ladder's limit: 512 from below, up to a hole of relative size 4^(-P/2) *)
Definition underLimit P (x:Z) : Prop := 15*chargeAt P x+40*scale (P-P/2)<=512*scale P.
(* the landing at size P - 1 exists from 8 X + 11 P + 95 on *)
Theorem landing_of P y : RegSz P -> 8*4^Z.of_nat P+11*Z.of_nat P+95<=y -> 100*y<=900*4^Z.of_nat P -> lin3xw4_visit.landing P y.
Proof.
 intros R Lo Hi. pose proof (proj1 R) as Big. pose proof (lin3h78_wide.toll_form _ R) as T. pose proof (lin3h78_wide.ap_form _ R) as A.
 pose proof (lin3w11_rows.size_pow _ Big) as Sp.
 pose proof (lin3e108_end.UKg_gen (P-1) ltac:(lia)) as U. rewrite lin3e108_end.UKg_C in U. change (lin3d25_window.UoN (P-1)+lin3s6_kd.KdC (P-1)) with (tollL (P-1)) in U.
 pose proof (lin3e9_inv.AP_closed (P-1) ltac:(lia)) as B. pose proof (lin3xe3_num.kap_small (P-1)) as Kp. pose proof (lin3e35_hcr.pow4_L (P-1)) as L. replace (S (P-1)) with P in L by lia.
 split;[lia|]. split;lia.
Qed.
Theorem strip_find P y : RegSz P -> 8*4^Z.of_nat P+11*Z.of_nat P+95<=y -> underLimit P y -> exists n,(S n<=P/2)%nat /\ onStrip P (S n) y.
Proof.
 intros R Lo Hi. pose proof (proj1 R) as Big. assert (P2:(488<=P/2)%nat) by (apply Nat.div_le_lower_bound;lia). assert (P3:(P/2<P)%nat) by (apply Nat.div_lt;lia).
 destruct (strip_up P y (P/2-1)) as (n & N1 & O).
 - cbn [raise]. rewrite scaleS. unfold lin3e775_seed.lowStart,chargeAt. change (scale P) with (4^Z.of_nat P). lia.
 - pose proof (raise_closed (S (S (P/2-1))) P ltac:(lia)) as C. replace (S P-S (S (P/2-1)))%nat with (P-P/2)%nat in C by lia. rewrite scaleS in C.
   unfold underLimit in Hi. unfold lin3e775_seed.lowStart. lia.
 - exists n. split;[lia|exact O].
Qed.
Section Row.
Variables (k j:nat).
Hypothesis K : (7<=k)%nat.
Hypothesis J : (j+4<=k)%nat.
Local Notation d := (rD k j).
Local Notation r := (rR k j).
Local Notation P := (dP (rD k j)).
Local Notation y := (price k j).
Local Notation X := (4^Z.of_nat (dP (rD k j))).
Lemma row_scale : (2<=dh d)%nat /\ (3*dh d+4<=P)%nat.
Proof. pose proof (proj1 (lin3xw4_res.row_seeded k j K J)) as B. split;[|exact B]. destruct j as [|[|z]];[change (2<=k+7)%nat|change (2<=k+9)%nat|change (2<=lin3e270_range.span k (lin3e584_row.rowIndex z))%nat;unfold lin3e270_range.span];lia. Qed.
(* what every date of the row needs, whatever its price *)
Definition rowDate (m:nat) : Prop := (S (rU k j)<rM k j)%nat /\ (2*(16*k+80)<=rU k j)%nat /\ (rM k j<=m)%nat /\ (0<wideMarker d r (m-1))%nat.
Theorem deep_date m : rowDate m -> (rU k j mod 2=0)%nat -> 8*X+11*Z.of_nat P+95<=y -> underLimit P y -> exists n,lin3xw4_link.deepDate d r (rU k j) m (S j) n.
Proof.
 intros (Jm & Bg & Lm & Last) Ev Lo Hi. pose proof (lin3xu0_row.row_reg k j K J) as RA. pose proof (proj1 RA) as Rs0. pose proof (proj1 Rs0) as Big.
 pose proof (lin3h78_wide.ap_form _ Rs0) as Ap. assert (X0:0<X) by (apply Z.pow_pos_nonneg;lia).
 assert (Hy:60*y<=512*X).
 { unfold underLimit,chargeAt in Hi. pose proof (scale_pos (P-P/2)). change (scale P) with X in Hi. lia. }
 destruct (strip_find P y Rs0 Lo Hi) as (n & N2 & On). exists n. destruct row_scale as (H2 & H3).
 pose proof (lin3xu0_row.row_ready k j K J ltac:(lia)) as Rd.
 assert (P2:(2*(P/2)<=P)%nat) by apply Nat.Div0.mul_div_le.
 unfold lin3xw4_link.deepDate. cbv zeta. change (lin3e570_row.rowPrice d r (rU k j)) with y.
 split;[exact RA|]. split;[exact (lin3xu0_row.row_plain k j K J)|]. split;[rewrite (lin3xu0_row.row_kap k j K J);exact (lin3e305_room.kap_all k (S j) ltac:(lia))|].
 split;[intros _;exact Rd|]. split;[lia|]. split;[lia|].
 split;[refine (lin3xu0_row.over_quarter k j _ K J _);lia|]. split;[lia|]. split;[lia|]. split.
 - split;[exact Ev|]. split;[exact (landing_of P y Rs0 Lo ltac:(lia))|]. split;[exact On|]. split;[exact H2|]. split;[lia|]. split;[exact N2|].
   apply (lin3xw4_res.row_windowed k j y K J). destruct Rd as (_ & _ & _ & _ & _ & Mk). exact (Mk (rU k j) (rU k j/2)%nat (le_n _) (le_n _)).
 - split;[exact Last|]. split;[intros a A;exact (lin3i12_fee.basic_early _ _ _ _ _ a (lin3xu0_row.row_basic k j K J) A)|]. exact (lin3xu0_row.row_clear k j (S (rU k j)) K J ltac:(lia)).
Qed.
Local Notation deepT n m := (lin3xw4_visit.deepRow (fun P=>lin3xu2_row.highBack P n) d r (rU k j) m).
(* THE VISIT AND THE READING OF THE ROW *)
Theorem deep_row m : rowDate m -> (rU k j mod 2=0)%nat -> 8*X+11*Z.of_nat P+95<=y -> underLimit P y -> exists n,
 lin3xw4_link.deepDate d r (rU k j) m (S j) n /\
 (forall A R z c,lin3e666_tail.flexible P A -> lin3e674_clock.walkingVisits P (lin3e570_row.rowIn d r) m A -> A R (rU k j) z c -> lin3e729_caller.returnedRow d r (rU k j) z [] ->
   exists dst,c -[lin3r_rules.tm]->* dst /\ A (deepT n m R) m [] dst) /\
 (forall mg fr lo hi,lin3xs6_z_f10_guard.rOK mg -> lin3xs6_z_f10_guard.rOK (mg+1) -> (Z.to_nat (mg-536870912)+(Pnx P+39)<=lo)%nat -> (hi+lin3f27_link.rowGrow d r (rU k j) m+4<=lin3e714_train.limit P)%nat ->
   lin3ya8_z_xv4_link.walkB mg P (fr,3%nat) (lin3xw4_link.deepFront (rU k j),3%nat) lo hi (lin3f27_link.rowGrow d r (rU k j) m) 1 (deepT n m)).
Proof.
 intros Rd Ev Lo Hi. destruct (deep_date m Rd Ev Lo Hi) as (n & H). exists n. split;[exact H|]. split.
 - intros A R z c Fl Wk St Rt. pose proof (lin3xw4_link.high_slot d r (rU k j) m (S j) n H) as _. pose proof (lin3xw4_link.old_intact d r (rU k j) m (S j) n H) as Old.
   destruct (lin3xw4_link.slot_deep d r (rU k j) m (S j) n H) as (js & g & b & F & Fee & _).
   pose proof H as (RA & _ & _ & Rdy & Jm & X12 & Q & _ & _ & (_ & Ld & On & H2 & N1 & _ & W) & _). destruct (Rdy ltac:(lia)) as (V & L & Rp & Du & Li & Mk).
   apply (lin3xw4_visit.deep_visit (fun P=>lin3xu2_row.highBack P n) A d r (S j) (rU k j) m R z c Fl Wk ltac:(lia) Rdy Q ltac:(lia) Ld Ev ltac:(lia));[|rewrite F;exact Fee|exact St|exact Rt].
   exact (lin3xw4_visit.strip_walk d r (rU k j) V Rp Du Li Mk Old ltac:(lia) ltac:(lia) Ld H2 n N1 W On).
 - intros mg fr lo hi R0 R1 Q1 Q2. exact (lin3xw4_link.deep_walk d r (rU k j) m (S j) n H mg fr lo hi R0 R1 Q1 Q2).
Qed.
(* WHAT IS LEFT of a row in the gap (row_miss: AP < price < toll) after the lean and the deep date *)
Definition miss_rest : Prop :=
 ((rU k j mod 2=0)%nat /\ y<8*X+11*Z.of_nat P+95) \/                          (* bottom sliver: width 14 P + 107 above AP *)
 ((rU k j mod 2=0)%nat /\ ~underLimit P y /\ 100*y<867*X) \/                 (* 128/15 X .. 8.67 X : the register falls as a whole train *)
 1066*X<100*y \/                                                              (* top sliver 10.66 X .. toll *)
 S (rU k j)=rM k j \/ (rU k j<2*(16*k+80))%nat \/ wideMarker d r (rM k j-1)=0%nat.
Theorem miss_split : row_miss k j -> (lin3xv4_link.leanDate d r (rU k j) (rM k j) (S j)) \/ (exists n,lin3xw4_link.deepDate d r (rU k j) (rM k j) (S j) n) \/ miss_rest.
Proof.
 intros (Jm & A & T). unfold miss_rest.
 destruct (Nat.eq_dec (S (rU k j)) (rM k j)) as [E|E];[tauto|]. destruct (Nat.lt_ge_cases (rU k j) (2*(16*k+80))) as [B|B];[tauto|].
 destruct (Nat.eq_dec (wideMarker d r (rM k j-1)) 0) as [W|W];[tauto|]. destruct (Z_lt_dec (1066*X) (100*y)) as [U|U];[tauto|].
 assert (Rd:rowDate (rM k j)) by (unfold rowDate;repeat split;lia).
 assert (Ln:((rU k j mod 2=0)%nat -> 867*X<=100*y) -> lin3xv4_link.leanDate d r (rU k j) (rM k j) (S j)).
 { intro Ev. pose proof (lin3xu0_row.row_reg k j K J) as Rg. pose proof (proj1 Rg) as Rs0. pose proof (lin3h78_wide.ap_form _ Rs0) as Ap. pose proof (lin3w11_rows.size_pow _ (proj1 Rs0)) as Sp.
   unfold lin3xv4_link.leanDate. cbv zeta. change (lin3e570_row.rowPrice d r (rU k j)) with y.
   split;[exact Rg|]. split;[exact (lin3xu0_row.row_plain k j K J)|]. split;[rewrite (lin3xu0_row.row_kap k j K J);exact (lin3e305_room.kap_all k (S j) ltac:(lia))|].
   split;[intros _;exact (lin3xu0_row.row_ready k j K J ltac:(lia))|]. split;[lia|]. split;[lia|].
   split;[refine (lin3xu0_row.over_quarter k j _ K J _);lia|]. split;[exact A|]. split;[lia|]. split;[exact Ev|]. split;[lia|].
   split;[intros a I;exact (lin3i12_fee.basic_early _ _ _ _ _ a (lin3xu0_row.row_basic k j K J) I)|]. exact (lin3xu0_row.row_clear k j (S (rU k j)) K J ltac:(lia)). }
 destruct (Nat.eq_dec (rU k j mod 2) 0) as [Ev|Od];[|left;apply Ln;intro;lia].
 destruct (Z_le_gt_dec (867*X) (100*y)) as [H|H];[left;apply Ln;intro;exact H|].
 destruct (Z_lt_dec y (8*X+11*Z.of_nat P+95)) as [S0|S0];[tauto|].
 destruct (Z_le_gt_dec (15*chargeAt P y+40*scale (P-P/2)) (512*scale P)) as [U1|U1].
 - right. left. exact (deep_date (rM k j) Rd Ev ltac:(lia) U1).
 - right. right. right. left. split;[exact Ev|]. split;[unfold underLimit;lia|lia].
Qed.
End Row.
Definition GAP_rest (k:nat) : Prop := exists j,(j+5<=k)%nat /\ row_miss k j /\ miss_rest k j.
(* GAP_miss of rows_cover is a list of rows that are leaned or deep, or GAP_rest *)
Theorem gap_shrinks k : (7<=k)%nat -> lin3xv6_cover.GAP_miss k -> GAP_rest k \/
 exists j,(j+5<=k)%nat /\ row_miss k j /\ (lin3xv4_link.leanDate (rD k j) (rR k j) (rU k j) (rM k j) (S j) \/ exists n,lin3xw4_link.deepDate (rD k j) (rR k j) (rU k j) (rM k j) (S j) n).
Proof.
 intros K (j & J & M). destruct (miss_split k j K ltac:(lia) M) as [A|[A|A]];[right|right|left];exists j;(split;[exact J|split;[exact M|]]);[left;exact A|right;exact A|exact A].
Qed.
